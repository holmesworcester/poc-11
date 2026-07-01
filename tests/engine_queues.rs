use linktoy::core::admit::admission_plan;
use linktoy::core::admit::admit;
use linktoy::core::admit::Admitted;
use linktoy::core::effects::{EffectRequest, EffectResult};
use linktoy::core::engine::{
    runtime_engine_invariant_holds_core, EdgeAddr, EngineState, RecordedDependency,
    RuntimeAssertedOffer, Storage, ValidityEntry,
};
use linktoy::core::index::Index;
use linktoy::core::item::{fact_id, FactId};
use linktoy::core::offer::{Binding, Key, Offer, Polarity, Role, Scope, ValidatedOffer};
use linktoy::core::projector::{EmittedFact, ProjectOutcome, Projector};
use linktoy::core::turn::{self, TurnOutcome};
use linktoy::core::typestate::{Asserted, Context, Validity};
use linktoy::facts::link::{
    fixed_link_content, projected_from_engine, valid_link_key, Link, LinkProjector, LINK,
};
use linktoy::helpers::sqlite_unproven::SqliteIndex;
use std::cell::RefCell;

fn temp_db() -> (tempfile::TempDir, String) {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("engine.db").display().to_string();
    (dir, path)
}

fn link(label: &str, prev: Option<FactId>, root: Option<FactId>) -> Link {
    Link {
        content: fixed_link_content(0, label),
        prev,
        root,
    }
}

fn link_id(l: &Link) -> FactId {
    fact_id(&LinkProjector::encode(l))
}

fn store(idx: &SqliteIndex, item: Link, ts: u64) -> FactId {
    admit::<LinkProjector>(item, ts, idx).unwrap().id()
}

fn assert_valid(engine: &EngineState<LinkProjector>, id: FactId) {
    assert_eq!(engine.validity.get(&id), Some(&Validity::Valid));
}

fn assert_validated_offer_provenance(engine: &EngineState<LinkProjector>) {
    assert!(
        engine.runtime_invariant_holds(),
        "runtime engine invariant must hold"
    );
    for vo in engine.validated() {
        assert_eq!(
            engine.validity.get(&vo.owner()),
            Some(&Validity::Valid),
            "validated offer must come from a valid owner"
        );
        assert_eq!(vo.role, LINK);
    }
}

fn assert_projected_link_report(
    engine: &EngineState<LinkProjector>,
    id: FactId,
    root: FactId,
    ids: &[FactId],
) {
    let report = projected_from_engine(engine, id)
        .unwrap_or_else(|| panic!("missing projected report for {id:?}"));
    assert!(report.complete);
    assert_eq!(report.root, root);
    assert_eq!(report.depth, ids.len() as u64 - 1);
    assert_eq!(report.length, ids.len() as u64);
    assert_eq!(report.ids, ids);
}

fn assert_recorded_dependency(
    engine: &EngineState<LinkProjector>,
    consumer: FactId,
    provider: FactId,
    root: FactId,
) {
    let addr = EdgeAddr {
        role: LINK,
        scope: Scope::Local,
        key: valid_link_key(provider, root),
    };
    assert!(
        engine
            .dependencies()
            .iter()
            .any(|dep| dep.consumer == consumer && dep.provider == provider && dep.addr == addr),
        "missing recorded dependency consumer={consumer:?} provider={provider:?}"
    );
}

fn runtime_offer(owner: FactId, role: Role, key: Key) -> ValidatedOffer {
    ValidatedOffer {
        owner,
        role,
        scope: Scope::Local,
        key,
        polarity: Polarity::Additive,
        binding: Binding::Forward,
    }
}

fn runtime_addr(role: Role, key: Key) -> EdgeAddr {
    EdgeAddr {
        role,
        scope: Scope::Local,
        key,
    }
}

#[test]
fn runtime_invariant_kernel_rejects_fabricated_validated_offer() {
    let owner = [1; 32];
    let key = Key([2; 32]);
    let addr = runtime_addr(LINK, key);
    let validity = vec![ValidityEntry {
        id: owner,
        validity: Validity::Valid,
    }];
    let validated = vec![runtime_offer(owner, LINK, key)];
    let dependencies = vec![];

    assert!(
        !runtime_engine_invariant_holds_core(&vec![], &validity, &validated, &dependencies),
        "a valid owner is not enough; the validated offer must come from an asserted offer"
    );

    let asserted = vec![RuntimeAssertedOffer { owner, addr }];
    assert!(runtime_engine_invariant_holds_core(
        &asserted,
        &validity,
        &validated,
        &dependencies
    ));
}

#[test]
fn runtime_invariant_kernel_rejects_unbacked_dependency() {
    let consumer = [3; 32];
    let provider = [4; 32];
    let key = Key([5; 32]);
    let addr = runtime_addr(LINK, key);
    let validity = vec![
        ValidityEntry {
            id: consumer,
            validity: Validity::Valid,
        },
        ValidityEntry {
            id: provider,
            validity: Validity::Valid,
        },
    ];
    let asserted = vec![RuntimeAssertedOffer {
        owner: provider,
        addr,
    }];
    let validated = vec![runtime_offer(provider, LINK, key)];
    let good_dependency = RecordedDependency {
        consumer,
        provider,
        addr,
    };

    assert!(runtime_engine_invariant_holds_core(
        &asserted,
        &validity,
        &validated,
        &vec![good_dependency]
    ));

    let wrong_addr_dependency = RecordedDependency {
        addr: runtime_addr(LINK, Key([6; 32])),
        ..good_dependency
    };
    assert!(
        !runtime_engine_invariant_holds_core(
            &asserted,
            &validity,
            &validated,
            &vec![wrong_addr_dependency]
        ),
        "dependencies must be backed by a matching validated provider offer"
    );

    let invalid_provider = vec![
        ValidityEntry {
            id: consumer,
            validity: Validity::Valid,
        },
        ValidityEntry {
            id: provider,
            validity: Validity::Invalid,
        },
    ];
    assert!(
        !runtime_engine_invariant_holds_core(
            &asserted,
            &invalid_provider,
            &validated,
            &vec![good_dependency]
        ),
        "dependencies must point to providers that are valid in the runtime index"
    );
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct AdmissionItem {
    tag: u8,
    durable: bool,
}

#[derive(Default)]
struct AdmissionState;

struct AdmissionProjector;

const ADMISSION_ROLE: Role = Role(40);

impl Projector for AdmissionProjector {
    type Item = AdmissionItem;
    type State = AdmissionState;
    type Update = ();

    fn encode(item: &Self::Item) -> Vec<u8> {
        vec![0xC0, item.tag, u8::from(item.durable)]
    }

    fn decode(bytes: &[u8]) -> Result<Self::Item, String> {
        match bytes {
            [0xC0, tag, durable] if *durable <= 1 => Ok(AdmissionItem {
                tag: *tag,
                durable: *durable == 1,
            }),
            _ => Err("not an admission item".to_string()),
        }
    }

    fn durable(item: &Self::Item) -> bool {
        item.durable
    }

    fn extract(item: &Self::Item) -> Vec<Offer<Asserted>> {
        vec![Offer::offer(
            ADMISSION_ROLE,
            Key(fact_id(&Self::encode(item))),
        )]
    }

    fn project(_item: &Admitted<Self::Item>, _ctx: Context) -> ProjectOutcome<Self::Update> {
        ProjectOutcome {
            validity: Validity::Valid,
            emitted: vec![],
            updates: vec![],
        }
    }

    fn update_owner(_update: &Self::Update) -> FactId {
        [0; 32]
    }

    fn apply_update(_st: &mut Self::State, _update: Self::Update) {}
}

#[derive(Default)]
struct RecordingIndex {
    inserted: RefCell<Vec<InsertedRecord>>,
    flushed: RefCell<Vec<FlushedRecord>>,
}

type InsertedRecord = (FactId, Vec<Offer<Asserted>>, u64);
type FlushedRecord = (FactId, Vec<u8>, u64);

impl Index for RecordingIndex {
    fn insert_asserted(
        &self,
        owner: FactId,
        edges: &[Offer<Asserted>],
        ts: u64,
    ) -> Result<(), String> {
        self.inserted.borrow_mut().push((owner, edges.to_vec(), ts));
        Ok(())
    }

    fn flush_fact(&self, id: FactId, bytes: &[u8], ts: u64) -> Result<(), String> {
        self.flushed.borrow_mut().push((id, bytes.to_vec(), ts));
        Ok(())
    }

    fn load_fact(&self, _id: &FactId) -> Result<Option<Vec<u8>>, String> {
        Ok(None)
    }

    fn offers_for_key(
        &self,
        _role: Role,
        _scope: Scope,
        _key: &Key,
    ) -> Result<Vec<FactId>, String> {
        Ok(vec![])
    }

    fn needs_for_key(&self, _role: Role, _scope: Scope, _key: &Key) -> Result<Vec<FactId>, String> {
        Ok(vec![])
    }

    fn window(&self, _n: usize) -> Result<Vec<FactId>, String> {
        Ok(vec![])
    }

    fn total_facts(&self) -> Result<usize, String> {
        Ok(self.flushed.borrow().len())
    }

    fn total_edges(&self) -> Result<usize, String> {
        Ok(self
            .inserted
            .borrow()
            .iter()
            .map(|(_, edges, _)| edges.len())
            .sum())
    }
}

fn assert_asserted_edges_eq(left: &[Offer<Asserted>], right: &[Offer<Asserted>]) {
    assert_eq!(left.len(), right.len());
    for (left, right) in left.iter().zip(right.iter()) {
        assert_eq!(left.kind, right.kind);
        assert_eq!(left.role, right.role);
        assert_eq!(left.scope, right.scope);
        assert_eq!(left.key, right.key);
        assert_eq!(left.polarity, right.polarity);
        assert_eq!(left.binding, right.binding);
    }
}

#[test]
fn admit_uses_one_plan_for_returned_token_asserted_edges_and_durable_bytes() {
    let idx = RecordingIndex::default();
    let item = AdmissionItem {
        tag: 7,
        durable: true,
    };
    let plan = admission_plan::<AdmissionProjector>(item.clone());

    let admitted = admit::<AdmissionProjector>(item.clone(), 42, &idx).unwrap();

    assert_eq!(admitted.item(), &item);
    assert_eq!(admitted.id(), plan.id());
    let inserted = idx.inserted.borrow();
    assert_eq!(inserted.len(), 1);
    assert_eq!(inserted[0].0, plan.id());
    assert_asserted_edges_eq(&inserted[0].1, plan.edges());
    assert_eq!(inserted[0].2, 42);
    assert_eq!(
        idx.flushed.borrow().as_slice(),
        &[(plan.id(), plan.bytes().to_vec(), 42)]
    );
}

#[test]
fn admit_skips_durable_write_only_when_plan_is_volatile() {
    let idx = RecordingIndex::default();
    let item = AdmissionItem {
        tag: 8,
        durable: false,
    };
    let plan = admission_plan::<AdmissionProjector>(item.clone());

    let admitted = admit::<AdmissionProjector>(item, 43, &idx).unwrap();

    assert_eq!(admitted.id(), plan.id());
    let inserted = idx.inserted.borrow();
    assert_eq!(inserted.len(), 1);
    assert_eq!(inserted[0].0, plan.id());
    assert_asserted_edges_eq(&inserted[0].1, plan.edges());
    assert_eq!(inserted[0].2, 43);
    assert!(idx.flushed.borrow().is_empty());
}

#[test]
fn demand_for_head_pulls_stored_parent_chain_into_memory() {
    let (_dir, db) = temp_db();
    let idx = SqliteIndex::open(&db).unwrap();

    let root = link("root", None, None);
    let root_id = store(&idx, root, 1);
    let mid = link("mid", Some(root_id), Some(root_id));
    let mid_id = store(&idx, mid, 2);
    let head = link("head", Some(mid_id), Some(root_id));
    let head_id = store(&idx, head, 3);

    let mut engine = EngineState::<LinkProjector>::new();
    engine.enqueue_admit(head_id);
    let steps = turn::drain(&mut engine, &idx, 100).unwrap();

    assert!(steps > 0);
    assert_eq!(engine.mem.len(), 3);
    assert_valid(&engine, root_id);
    assert_valid(&engine, mid_id);
    assert_valid(&engine, head_id);
    assert_eq!(engine.pending_admit_len(), 0);
    assert_eq!(engine.pending_project_len(), 0);
    assert_eq!(engine.pending_query_len(), 0);
    assert_validated_offer_provenance(&engine);
    assert_projected_link_report(&engine, head_id, root_id, &[root_id, mid_id, head_id]);
    assert_recorded_dependency(&engine, mid_id, root_id, root_id);
    assert_recorded_dependency(&engine, head_id, mid_id, root_id);
}

#[test]
fn later_in_memory_parent_admission_wakes_stored_child() {
    let (_dir, db) = temp_db();
    let idx = SqliteIndex::open(&db).unwrap();

    let root = link("root", None, None);
    let root_id = link_id(&root);
    let child_id = store(&idx, link("child", Some(root_id), Some(root_id)), 1);

    let mut engine = EngineState::<LinkProjector>::new();
    engine.enqueue_admit(child_id);
    turn::drain(&mut engine, &idx, 100).unwrap();

    assert_eq!(engine.mem.len(), 1);
    assert_eq!(engine.validity.get(&child_id), Some(&Validity::Invalid));
    assert!(
        projected_from_engine(&engine, child_id).is_none(),
        "unready facts must not produce projector-owned read-model state"
    );

    let admitted_root = engine.admit_item(root);
    assert_eq!(admitted_root, root_id);
    turn::drain(&mut engine, &idx, 100).unwrap();

    assert_eq!(engine.mem.len(), 2);
    assert_valid(&engine, root_id);
    assert_valid(&engine, child_id);
    assert_eq!(engine.pending_admit_len(), 0);
    assert_eq!(engine.pending_project_len(), 0);
    assert_eq!(engine.pending_query_len(), 0);
    assert_validated_offer_provenance(&engine);
    assert_projected_link_report(&engine, child_id, root_id, &[root_id, child_id]);
}

#[test]
fn requeueing_valid_fact_does_not_duplicate_validated_offers() {
    let (_dir, db) = temp_db();
    let idx = SqliteIndex::open(&db).unwrap();

    let root_id = store(&idx, link("root", None, None), 1);

    let mut engine = EngineState::<LinkProjector>::new();
    engine.enqueue_admit(root_id);
    turn::drain(&mut engine, &idx, 100).unwrap();
    assert_valid(&engine, root_id);
    assert_eq!(engine.validated().len(), 1);

    engine.enqueue_project(root_id);
    turn::drain(&mut engine, &idx, 100).unwrap();

    assert_valid(&engine, root_id);
    assert_eq!(
        engine.validated().len(),
        1,
        "a validated owner/address should be promoted only once"
    );
    assert_eq!(engine.pending_admit_len(), 0);
    assert_eq!(engine.pending_project_len(), 0);
    assert_eq!(engine.pending_query_len(), 0);
    assert_validated_offer_provenance(&engine);
}

#[derive(Clone)]
struct EmitItem(u8);

#[derive(Default)]
struct EmitState;

struct EmitProjector;

const EMIT: Role = Role(10);

impl Projector for EmitProjector {
    type Item = EmitItem;
    type State = EmitState;
    type Update = ();

    fn encode(item: &Self::Item) -> Vec<u8> {
        vec![0xE0, item.0]
    }

    fn decode(bytes: &[u8]) -> Result<Self::Item, String> {
        match bytes {
            [0xE0, value] => Ok(EmitItem(*value)),
            _ => Err("not an emit item".to_string()),
        }
    }

    fn extract(item: &Self::Item) -> Vec<Offer<Asserted>> {
        vec![Offer::offer(EMIT, Key(fact_id(&Self::encode(item))))]
    }

    fn project(item: &Admitted<Self::Item>, _ctx: Context) -> ProjectOutcome<Self::Update> {
        let emitted = if item.item().0 == 0 {
            vec![EmittedFact {
                bytes: Self::encode(&EmitItem(1)),
            }]
        } else {
            vec![]
        };
        ProjectOutcome {
            validity: Validity::Valid,
            emitted,
            updates: vec![],
        }
    }

    fn update_owner(_update: &Self::Update) -> FactId {
        [0; 32]
    }

    fn apply_update(_st: &mut Self::State, _update: Self::Update) {}
}

struct EmptyStorage;

impl Storage for EmptyStorage {
    fn load_fact(&self, _id: &FactId) -> Result<Option<Vec<u8>>, String> {
        Ok(None)
    }

    fn offerers_for(&self, _addr: EdgeAddr) -> Result<Vec<FactId>, String> {
        Ok(vec![])
    }

    fn needers_for(&self, _addr: EdgeAddr) -> Result<Vec<FactId>, String> {
        Ok(vec![])
    }
}

#[test]
fn emitted_facts_reenter_the_in_memory_worklist() {
    let mut engine = EngineState::<EmitProjector>::new();
    let seed_id = engine.admit_item(EmitItem(0));
    let emitted_id = fact_id(&EmitProjector::encode(&EmitItem(1)));

    turn::drain(&mut engine, &EmptyStorage, 100).unwrap();

    assert!(engine.mem.contains(&seed_id));
    assert!(engine.mem.contains(&emitted_id));
    assert_eq!(engine.validity.get(&seed_id), Some(&Validity::Valid));
    assert_eq!(engine.validity.get(&emitted_id), Some(&Validity::Valid));
}

#[derive(Clone)]
enum GateItem {
    NeedsRoleA { key: Key, offer: Key },
    ProviderRoleA { key: Key },
    ProviderRoleB { key: Key },
    InvalidEmitter,
    Emitted,
}

#[derive(Default)]
struct GateState {
    calls: usize,
}

struct GateProjector;

struct GateUpdate {
    owner: FactId,
}

const GATE_A: Role = Role(20);
const GATE_B: Role = Role(21);

impl Projector for GateProjector {
    type Item = GateItem;
    type State = GateState;
    type Update = GateUpdate;

    fn encode(item: &Self::Item) -> Vec<u8> {
        let mut bytes = vec![0xA0];
        match item {
            GateItem::NeedsRoleA { key, offer } => {
                bytes.push(0);
                bytes.extend_from_slice(&key.0);
                bytes.extend_from_slice(&offer.0);
            }
            GateItem::ProviderRoleB { key } => {
                bytes.push(1);
                bytes.extend_from_slice(&key.0);
            }
            GateItem::ProviderRoleA { key } => {
                bytes.push(4);
                bytes.extend_from_slice(&key.0);
            }
            GateItem::InvalidEmitter => {
                bytes.push(2);
            }
            GateItem::Emitted => {
                bytes.push(3);
            }
        }
        bytes
    }

    fn decode(bytes: &[u8]) -> Result<Self::Item, String> {
        match bytes {
            [0xA0, 3] => Ok(GateItem::Emitted),
            _ => Err("gate decode is only needed for emitted facts".to_string()),
        }
    }

    fn extract(item: &Self::Item) -> Vec<Offer<Asserted>> {
        match item {
            GateItem::NeedsRoleA { key, offer } => {
                vec![Offer::need(GATE_A, *key), Offer::offer(GATE_A, *offer)]
            }
            GateItem::ProviderRoleA { key } => vec![Offer::offer(GATE_A, *key)],
            GateItem::ProviderRoleB { key } => vec![Offer::offer(GATE_B, *key)],
            GateItem::InvalidEmitter => vec![],
            GateItem::Emitted => vec![],
        }
    }

    fn project(item: &Admitted<Self::Item>, _ctx: Context) -> ProjectOutcome<Self::Update> {
        let updates = vec![GateUpdate { owner: item.id() }];
        match item.item() {
            GateItem::InvalidEmitter => ProjectOutcome {
                validity: Validity::Invalid,
                emitted: vec![EmittedFact {
                    bytes: Self::encode(&GateItem::Emitted),
                }],
                updates,
            },
            _ => ProjectOutcome {
                validity: Validity::Valid,
                emitted: vec![],
                updates,
            },
        }
    }

    fn update_owner(update: &Self::Update) -> FactId {
        update.owner
    }

    fn apply_update(st: &mut Self::State, _update: Self::Update) {
        st.calls += 1;
    }
}

#[test]
fn unmet_need_is_rejected_before_projector_can_emit_updates_or_promote() {
    let missing = Key([7; 32]);
    let offered = Key([8; 32]);
    let mut engine = EngineState::<GateProjector>::new();
    let id = engine.admit_item(GateItem::NeedsRoleA {
        key: missing,
        offer: offered,
    });

    turn::drain(&mut engine, &EmptyStorage, 100).unwrap();

    assert_eq!(engine.validity.get(&id), Some(&Validity::Invalid));
    assert!(engine.validated().is_empty());
}

#[test]
fn same_key_with_wrong_role_does_not_satisfy_verified_readiness() {
    let shared_key = Key([9; 32]);
    let child_offer = Key([10; 32]);
    let mut engine = EngineState::<GateProjector>::new();
    let provider = engine.admit_item(GateItem::ProviderRoleB { key: shared_key });
    turn::drain(&mut engine, &EmptyStorage, 100).unwrap();

    assert_eq!(engine.validity.get(&provider), Some(&Validity::Valid));
    assert_eq!(engine.validated().len(), 1);
    assert_eq!(engine.validated()[0].role, GATE_B);

    let needer = engine.admit_item(GateItem::NeedsRoleA {
        key: shared_key,
        offer: child_offer,
    });
    turn::drain(&mut engine, &EmptyStorage, 100).unwrap();

    assert_eq!(engine.validity.get(&needer), Some(&Validity::Invalid));
    assert_eq!(engine.validated().len(), 1);
}

#[test]
fn satisfied_needs_are_not_promoted_as_validated_offers() {
    let needed_key = Key([31; 32]);
    let own_offer = Key([32; 32]);
    let mut engine = EngineState::<GateProjector>::new();
    let provider = engine.admit_item(GateItem::ProviderRoleA { key: needed_key });
    turn::drain(&mut engine, &EmptyStorage, 100).unwrap();

    let needer = engine.admit_item(GateItem::NeedsRoleA {
        key: needed_key,
        offer: own_offer,
    });
    turn::drain(&mut engine, &EmptyStorage, 100).unwrap();

    assert_eq!(engine.validity.get(&provider), Some(&Validity::Valid));
    assert_eq!(engine.validity.get(&needer), Some(&Validity::Valid));
    assert!(
        engine
            .validated()
            .iter()
            .all(|offer| engine.validity.get(&offer.owner()) == Some(&Validity::Valid)),
        "validated context entries must have valid owners"
    );
    assert!(
        engine
            .validated()
            .iter()
            .any(|offer| offer.owner() == needer && offer.role == GATE_A && offer.key == own_offer),
        "valid needer should promote its own asserted offer"
    );
    assert!(
        !engine
            .validated()
            .iter()
            .any(|offer| offer.owner() == needer
                && offer.role == GATE_A
                && offer.key == needed_key),
        "validated context must not contain the needer's asserted need"
    );
}

#[test]
fn sqlite_edge_queries_keep_numeric_roles_separate() {
    let (_dir, db) = temp_db();
    let idx = SqliteIndex::open(&db).unwrap();
    let key = Key([44; 32]);
    let role_a_owner = [45; 32];
    let role_b_owner = [46; 32];

    idx.insert_asserted(role_a_owner, &[Offer::offer(GATE_A, key)], 1)
        .unwrap();
    idx.insert_asserted(role_b_owner, &[Offer::offer(GATE_B, key)], 2)
        .unwrap();

    assert_eq!(
        idx.offers_for_key(GATE_A, Scope::Local, &key).unwrap(),
        vec![role_a_owner]
    );
    assert_eq!(
        idx.offers_for_key(GATE_B, Scope::Local, &key).unwrap(),
        vec![role_b_owner]
    );
}

#[test]
fn child_with_wrong_root_domain_does_not_validate() {
    let (_dir, db) = temp_db();
    let idx = SqliteIndex::open(&db).unwrap();

    let root_a = link("root-a", None, None);
    let root_a_id = store(&idx, root_a, 1);
    let root_b = link("root-b", None, None);
    let root_b_id = store(&idx, root_b, 2);
    let child = link("child", Some(root_a_id), Some(root_b_id));
    let child_id = store(&idx, child, 3);

    let mut engine = EngineState::<LinkProjector>::new();
    engine.enqueue_admit(root_a_id);
    engine.enqueue_admit(root_b_id);
    engine.enqueue_admit(child_id);
    turn::drain(&mut engine, &idx, 100).unwrap();

    assert_valid(&engine, root_a_id);
    assert_valid(&engine, root_b_id);
    assert_eq!(engine.validity.get(&child_id), Some(&Validity::Invalid));
    assert!(
        !engine
            .validated()
            .iter()
            .any(|vo| vo.owner() == child_id && vo.key == valid_link_key(child_id, root_b_id)),
        "wrong-root child must not promote its claimed valid_link statement"
    );
}

#[test]
fn invalid_projection_output_does_not_emit_facts() {
    let mut engine = EngineState::<GateProjector>::new();
    let seed = engine.admit_item(GateItem::InvalidEmitter);
    let emitted = fact_id(&GateProjector::encode(&GateItem::Emitted));

    turn::drain(&mut engine, &EmptyStorage, 100).unwrap();

    assert_eq!(engine.validity.get(&seed), Some(&Validity::Invalid));
    assert!(engine.mem.contains(&seed));
    assert!(!engine.mem.contains(&emitted));
}

#[derive(Clone)]
struct BadUpdateItem;

#[derive(Default)]
struct BadUpdateState {
    applied: usize,
}

struct BadUpdateProjector;

struct BadUpdate {
    owner: FactId,
}

const BAD_UPDATE: Role = Role(30);

impl Projector for BadUpdateProjector {
    type Item = BadUpdateItem;
    type State = BadUpdateState;
    type Update = BadUpdate;

    fn encode(_item: &Self::Item) -> Vec<u8> {
        vec![0xB0]
    }

    fn decode(bytes: &[u8]) -> Result<Self::Item, String> {
        match bytes {
            [0xB0] => Ok(BadUpdateItem),
            _ => Err("not a bad-update item".to_string()),
        }
    }

    fn extract(_item: &Self::Item) -> Vec<Offer<Asserted>> {
        vec![Offer::offer(BAD_UPDATE, Key([12; 32]))]
    }

    fn project(_item: &Admitted<Self::Item>, _ctx: Context) -> ProjectOutcome<Self::Update> {
        ProjectOutcome {
            validity: Validity::Valid,
            emitted: vec![],
            updates: vec![BadUpdate { owner: [13; 32] }],
        }
    }

    fn update_owner(update: &Self::Update) -> FactId {
        update.owner
    }

    fn apply_update(st: &mut Self::State, _update: Self::Update) {
        st.applied += 1;
    }
}

#[test]
fn engine_rejects_projector_update_for_different_fact() {
    let mut engine = EngineState::<BadUpdateProjector>::new();
    let id = engine.admit_item(BadUpdateItem);

    let err = turn::drain(&mut engine, &EmptyStorage, 100).unwrap_err();

    assert!(err.contains("projector returned state update for a different fact"));
    assert!(engine.validated().is_empty());
    assert!(!engine.validity.contains_key(&id));
}

#[test]
fn turn_exposes_load_fact_effect_before_storage_is_interpreted() {
    let root = link("root", None, None);
    let root_id = link_id(&root);
    let mut engine = EngineState::<LinkProjector>::new();
    engine.enqueue_admit(root_id);

    let first = turn::turn(&mut engine).unwrap();
    assert_eq!(first, TurnOutcome::Effect(EffectRequest::LoadFact(root_id)));
    assert_eq!(engine.pending_admit_len(), 0);
    assert!(!engine.mem.contains(&root_id));

    turn::apply_effect(
        &mut engine,
        EffectResult::FactLoaded {
            id: root_id,
            bytes: Some(LinkProjector::encode(&root)),
        },
    )
    .unwrap();

    let second = turn::turn(&mut engine).unwrap();
    assert_eq!(
        second,
        TurnOutcome::Projected {
            id: root_id,
            validity: Some(Validity::Valid),
        }
    );
    assert_eq!(engine.validity.get(&root_id), Some(&Validity::Valid));
}

#[test]
fn turn_load_requests_take_priority_over_ready_projection() {
    let local = link("local", None, None);
    let remote = link("remote", None, None);
    let remote_id = link_id(&remote);
    let mut engine = EngineState::<LinkProjector>::new();
    let local_id = engine.admit_item(local);
    engine.enqueue_admit(remote_id);

    let first = turn::turn(&mut engine).unwrap();

    assert_eq!(
        first,
        TurnOutcome::Effect(EffectRequest::LoadFact(remote_id))
    );
    assert_eq!(engine.pending_admit_len(), 0);
    assert_eq!(
        engine.pending_project_len(),
        1,
        "turn must not also project the already queued local fact"
    );
    assert_eq!(engine.validity.get(&local_id), None);
}

#[test]
fn turn_need_queries_take_priority_over_projection() {
    let root_id = [55; 32];
    let child = link("child", Some(root_id), Some(root_id));
    let child_id = link_id(&child);
    let mut engine = EngineState::<LinkProjector>::new();
    let admitted = engine.admit_item(child);
    assert_eq!(admitted, child_id);

    let first = turn::turn(&mut engine).unwrap();

    assert_eq!(
        first,
        TurnOutcome::Effect(EffectRequest::QueryOfferers(EdgeAddr {
            role: LINK,
            scope: Scope::Local,
            key: valid_link_key(root_id, root_id),
        }))
    );
    assert_eq!(
        engine.pending_project_len(),
        1,
        "turn must not also project while servicing the need query"
    );
}

#[test]
fn apply_effect_missing_fact_does_not_create_validity_or_memory() {
    let id = [61; 32];
    let mut engine = EngineState::<LinkProjector>::new();

    turn::apply_effect(&mut engine, EffectResult::FactLoaded { id, bytes: None }).unwrap();

    assert!(!engine.mem.contains(&id));
    assert_eq!(engine.validity.get(&id), None);
    assert!(engine.validated().is_empty());
}

#[test]
fn apply_effect_rejects_mismatched_fact_bytes_before_indexing() {
    let root = link("root", None, None);
    let wrong_id = [62; 32];
    let mut engine = EngineState::<LinkProjector>::new();

    let err = turn::apply_effect(
        &mut engine,
        EffectResult::FactLoaded {
            id: wrong_id,
            bytes: Some(LinkProjector::encode(&root)),
        },
    )
    .unwrap_err();

    assert!(err.contains("hash does not match id"));
    assert!(!engine.mem.contains(&wrong_id));
    assert_eq!(engine.validity.get(&wrong_id), None);
    assert!(engine.validated().is_empty());
}

#[test]
fn apply_effect_query_results_only_enqueue_candidates() {
    let offerer = [71; 32];
    let needer = [72; 32];
    let addr = EdgeAddr {
        role: LINK,
        scope: Scope::Local,
        key: valid_link_key(offerer, offerer),
    };
    let mut engine = EngineState::<LinkProjector>::new();

    turn::apply_effect(
        &mut engine,
        EffectResult::OfferersLoaded {
            addr,
            ids: vec![offerer],
        },
    )
    .unwrap();
    assert_eq!(engine.pending_admit_len(), 1);
    assert_eq!(engine.pending_project_len(), 1);
    assert!(engine.validated().is_empty());

    turn::apply_effect(
        &mut engine,
        EffectResult::NeedersLoaded {
            addr,
            ids: vec![needer],
        },
    )
    .unwrap();
    assert_eq!(engine.pending_admit_len(), 2);
    assert_eq!(engine.pending_project_len(), 2);
    assert!(engine.validated().is_empty());
}

#[test]
fn drain_with_status_reports_drained_for_empty_worklist() {
    let mut engine = EngineState::<LinkProjector>::new();

    let outcome = turn::drain_with_status(&mut engine, &EmptyStorage, 0).unwrap();

    assert_eq!(outcome, turn::DrainOutcome::Drained { steps: 0 });
    assert!(!engine.has_pending_work());
}

#[test]
fn drain_with_status_reports_drained_when_exact_step_limit_finishes_work() {
    let mut engine = EngineState::<LinkProjector>::new();
    engine.admit_item(link("root", None, None));

    let outcome = turn::drain_with_status(&mut engine, &EmptyStorage, 2).unwrap();

    assert_eq!(outcome, turn::DrainOutcome::Drained { steps: 2 });
    assert!(!engine.has_pending_work());
    assert_eq!(engine.validated().len(), 1);
}

#[test]
fn drain_with_status_reports_step_limit_when_work_remains() {
    let root_id = [81; 32];
    let mut engine = EngineState::<LinkProjector>::new();
    engine.admit_item(link("child", Some(root_id), Some(root_id)));

    let outcome = turn::drain_with_status(&mut engine, &EmptyStorage, 1).unwrap();

    assert_eq!(outcome, turn::DrainOutcome::StepLimitReached { steps: 1 });
    assert!(engine.has_pending_work());
    assert!(engine.validated().is_empty());
}

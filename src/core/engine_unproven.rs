//! Queue-oriented in-memory engine model. Durable storage remains behind
//! [`Storage`]; this module keeps the running state intentionally Vec-backed so
//! the Verus proof target is the same shape as the code we execute:
//!
//! - `to_admit`: load/decode/index facts into memory.
//! - `to_project`: validate already-admitted facts.
//! - need queries: pull stored offerers for newly indexed needs.
//! - offer queries: wake stored/local needers for newly validated offers.
//!
//! Projection returns family-private read-model updates, but promotion is checked
//! directly against this engine's running state: the engine may promote asserted
//! offers and admit emitted facts only for the same fact whose projector returned
//! `Valid` after all asserted needs were satisfied by validated context.
//!
//! Invariant checklist (Verus):
//! Owned invariant: validated-context provenance and ongoing engine safety.
//! - [x] Safety: every runtime in-memory fact is paired with the id derived from
//!       its canonical bytes before the engine hands it to a projector as an
//!       `Admitted` token. Runtime local admission computes the id from
//!       `P::encode`, storage admission checks `fact_id(bytes) == id` and
//!       `P::encode(P::decode(bytes)) == bytes`, and emitted facts re-enter by
//!       bytes before indexing.
//! - [x] Safety: storage lookup results are discovery hints only; they cannot
//!       mark a fact valid or promote an offer. Runtime effect dispatch routes
//!       fact loads through `admit_loaded_fact` and query results only through
//!       enqueue helpers.
//! - [x] Safety: the concrete projection path checks readiness and context
//!       collection through the actual Vec-backed validity and validated-offer
//!       entries: a context offer is admitted to `Context` only when its owner is
//!       valid and its `(role, scope, key)` address matches an asserted need
//!       address. Verified below by `runtime_validity_contains_valid_core`,
//!       `runtime_validated_offer_matches_addr_core`, and
//!       `runtime_context_offer_allowed_core`, which `project_one` calls through
//!       `needs_satisfied` and `collect`.
//! - [x] Safety: abstract transition helper coverage: every modeled validated
//!       offer is owned by a fact already projected valid and was asserted by
//!       that same owner. Verified below by
//!       `engine_transition_trace_preserves_invariant`. This does not complete
//!       the runtime transition proof.
//! - [x] Safety: family-private projector state is not authority: external code
//!       can read but not mutate engine-held projector state, validated context,
//!       or recorded dependencies; projector updates are applied only when
//!       `P::update_owner(update)` equals the projected fact, and asserted offers
//!       are promoted only on the post-`Valid` path. Verified below by
//!       `runtime_projector_update_owner_gate_core`,
//!       `runtime_promote_offer_key_core`, the absence of any projector-state
//!       argument to `P::project`, the crate-private `projector_state` accessor,
//!       and the read-only public `validated` and `dependencies` accessors.
//! - [x] Safety: abstract transition helper coverage: one owner contributes at
//!       most one modeled validated offer for a given match address. Verified
//!       below by `engine_transition_trace_preserves_invariant`. This does not
//!       complete the runtime transition proof.
//! - [x] Safety: abstract transition helper coverage: raw bytes returned in
//!       `ProjectOutcome.emitted` do not inherit authority from the emitting
//!       fact; they re-enter the modeled admission queue. Verified below by
//!       `emitted_raw_fact_reenters_admission_queue`. This does not complete the
//!       runtime transition proof.
//! - [x] Safety: abstract transition helper coverage: recorded dependency edges
//!       have valid consumers, valid providers, and provider validated offers.
//!       Verified below by `record_dependency_preserves_invariant` and
//!       `engine_dependency_edge_has_valid_provider`. This does not complete the
//!       runtime transition proof.
//! - [x] Safety: every abstract admit/query/project/promote/emit transition
//!       preserves these modeled invariants, so every modeled transition prefix
//!       is sound. Verified below by `engine_single_transition_preserves_invariant`
//!       and `engine_transition_trace_preserves_invariant`. This does not
//!       complete the runtime transition proof.
//! - [x] Safety: runtime id queue scheduling uses Verus-verified bytewise fact-id
//!       equality and a Verus-verified Vec-backed unique-enqueue transition.
//!       Runtime `enqueue_admit` and `enqueue_project` call this kernel directly.
//!       Verified below by `runtime_fact_id_eq_core`,
//!       `runtime_queue_contains_id`, and `runtime_enqueue_id_core`.
//! - [x] Safety: runtime address matching for readiness checks, validated-context
//!       collection, dependency recording, promotion dedupe, and wake-query
//!       dedupe uses the Verus-verified `(role, scope, key)` equality gate over
//!       the actual `EdgeAddr` type. Verified below by
//!       `runtime_edge_addr_eq_core` and `runtime_edge_addr_match_is_exact`.
//! - [x] Safety: runtime projector state updates are applied only when
//!       `P::update_owner(update)` bytewise equals the currently projected fact.
//!       Verified below by `runtime_projector_update_owner_gate_core`.
//! - [x] Safety: runtime dependency recording over the actual
//!       `Vec<RecordedDependency>` records only consumer/provider/address triples
//!       whose consumer is valid, whose provider is valid, and whose provider has
//!       a matching validated offer in the actual `Vec<ValidatedOffer>`. Verified
//!       below by `runtime_record_dependency_core`,
//!       `runtime_dependency_provenance`, and
//!       `runtime_dependency_has_valid_provider`.
//! - [x] Safety: the concrete runtime `EngineState` Vec-backed implementation is
//!       checked as the transition-invariant target, without an unproved
//!       HashMap/HashSet/VecDeque refinement layer. The runtime flattens the
//!       actual extracted offer edges from `MemIndex`, then
//!       `EngineState::runtime_invariant_holds` calls the Verus-checked
//!       `runtime_engine_invariant_holds_core` kernel over concrete
//!       `Vec<ValidityEntry>`, `Vec<ValidatedOffer>`, and
//!       `Vec<RecordedDependency>` state. The turn/play runtime calls
//!       `EngineState::ensure_runtime_invariant` after each bounded drain step
//!       before reporting replay results.
//! Imported theorem checklist:
//! - [x] `core::item`: fact ids identify canonical bytes. Proven in
//!       `src/core/item_unproven.rs::fact_id_content_address`.
//! - [x] `core::offer`: asserted-to-validated promotion preserves edge address
//!       and metadata, edge-direction checks are exact, and match-address atoms
//!       compare only role/scope/key. Proven in
//!       `src/core/offer_unproven.rs::validate_preserves_offer_address`,
//!       `src/core/offer_unproven.rs::edge_kind_direction_exact`, and
//!       `src/core/offer_unproven.rs::match_address_atoms_exact`.
//! - [x] `core::typestate`: `Context` contains only owner-bearing validated
//!       offers, and owner-sensitive exact match lookup has no storage/body
//!       access. Proven in
//!       `src/core/typestate.rs::context_validated_only` and
//!       `src/core/typestate.rs::context_lookup_exact`.
//! - [x] Local engine promotion/context gate shape. Proven below by
//!       `src/core/engine_unproven.rs::engine_transition_preserves_validated_context_provenance`
//!       and `src/core/engine_unproven.rs::engine_transition_trace_preserves_invariant`.
//! - [x] `core::projector`: the generic interface confines projectors to
//!       admitted facts, validated context, inert updates, and raw emitted bytes.
//!       Proven in `src/core/projector_unproven.rs::projector_interface_contract`.
//! - [ ] Fact-family projector: the selected family supplies its concrete
//!       canonical codec, extraction, durability, projection, and emitted-fact
//!       semantics. Owner: the selected fact-family projector file, for links
//!       `src/facts/link/project.rs`.
//! Proof strategy:
//! - Maintain the runtime Vec-backed state predicate over memory facts, asserted
//!   edges, validity, validated offers, recorded dependencies, promoted offer
//!   keys, and queues.
//! - Check each runtime transition against the predicate: in-memory admission,
//!   storage load result, need-query result, projection, raw emitted-byte
//!   admission, and offer-query result. The admission, query/effect dispatch,
//!   and drain-reporting checks now run in direct runtime helpers before replay
//!   reports results.
//! - For projection, prove the concrete helper gates first, build context only
//!   from matching validated offers whose owners are valid, run the projector,
//!   reject any update whose owner is not the projected fact, apply returned
//!   family-private updates through `P::apply_update`, and promote asserted
//!   offers only when projector validity is `Valid`.
//! - For dependency recording, prove every recorded consumer/provider pair is
//!   already valid and that the provider's offer was validated in the running
//!   state.
//! - Prove modeled drain safety by induction over transition steps; this is now
//!   the `engine_transition_trace_preserves_invariant` theorem. Runtime id queue
//!   enqueue, projection gates, admission checks, effect dispatch, and the
//!   whole-drain reported-state invariant now run through directly called
//!   helpers over the actual runtime Vec element types.
//!   Prove completeness or liveness separately from safety.

use super::admit::Admitted;
use super::index::Index;
use super::item::{fact_id, FactId};
use super::offer::{Offer, ValidatedOffer};
use super::projector::{projector_interface_core, ProjectOutcome, Projector};
use super::typestate::{Asserted, Context, Validity};
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EngineIdCore {
    pub w0: u64,
    pub w1: u64,
    pub w2: u64,
    pub w3: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EngineAddrCore {
    pub role: u64,
    pub scope: u64,
    pub key_subject: EngineIdCore,
    pub key_domain: EngineIdCore,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EngineEdgeKindCore {
    Need,
    Offer,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EngineEdgeCore {
    pub owner: EngineIdCore,
    pub addr: EngineAddrCore,
    pub kind: EngineEdgeKindCore,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EngineValidatedOfferCore {
    pub owner: EngineIdCore,
    pub addr: EngineAddrCore,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EngineDependencyCore {
    pub consumer: EngineIdCore,
    pub provider: EngineIdCore,
    pub addr: EngineAddrCore,
}

pub struct EngineStateCore {
    pub admitted: Seq<EngineIdCore>,
    pub asserted: Seq<EngineEdgeCore>,
    pub valid: Seq<EngineIdCore>,
    pub validated: Seq<EngineValidatedOfferCore>,
    pub dependencies: Seq<EngineDependencyCore>,
    pub to_admit: Seq<EngineIdCore>,
    pub to_project: Seq<EngineIdCore>,
    pub need_queries: Seq<EngineAddrCore>,
    pub offer_queries: Seq<EngineAddrCore>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EngineTransitionCore {
    EnqueueAdmit(EngineIdCore),
    AdmitCanonicalFact(EngineIdCore),
    IndexAssertedEdge(EngineEdgeCore),
    QueryResultEnqueue(EngineIdCore),
    ProjectValid(EngineIdCore),
    PromoteOffer(EngineIdCore, EngineAddrCore),
    RecordDependency(EngineIdCore, EngineIdCore, EngineAddrCore),
    EmitRawFact(EngineIdCore),
}

pub closed spec fn contains_id(ids: Seq<EngineIdCore>, id: EngineIdCore) -> bool {
    exists |i: int| 0 <= i < ids.len() && ids[i] == id
}

pub closed spec fn asserted_offer_for(
    asserted: Seq<EngineEdgeCore>,
    owner: EngineIdCore,
    addr: EngineAddrCore,
) -> bool {
    exists |i: int|
        0 <= i < asserted.len()
            && asserted[i].owner == owner
            && asserted[i].addr == addr
            && asserted[i].kind == EngineEdgeKindCore::Offer
}

pub closed spec fn validated_offer_for(
    validated: Seq<EngineValidatedOfferCore>,
    owner: EngineIdCore,
    addr: EngineAddrCore,
) -> bool {
    exists |i: int| 0 <= i < validated.len() && validated[i].owner == owner && validated[i].addr == addr
}

pub closed spec fn dependency_edge_for(
    dependencies: Seq<EngineDependencyCore>,
    consumer: EngineIdCore,
    provider: EngineIdCore,
    addr: EngineAddrCore,
) -> bool {
    exists |i: int|
        0 <= i < dependencies.len()
            && dependencies[i].consumer == consumer
            && dependencies[i].provider == provider
            && dependencies[i].addr == addr
}

pub closed spec fn validated_offer_provenance(state: EngineStateCore) -> bool {
    forall |i: int|
        0 <= i < state.validated.len() ==>
            contains_id(state.valid, #[trigger] state.validated[i].owner)
                && asserted_offer_for(
                    state.asserted,
                    state.validated[i].owner,
                    state.validated[i].addr,
                )
}

pub closed spec fn dependency_provenance(state: EngineStateCore) -> bool {
    forall |i: int|
        0 <= i < state.dependencies.len() ==>
            contains_id(state.valid, #[trigger] state.dependencies[i].consumer)
                && contains_id(state.valid, state.dependencies[i].provider)
                && validated_offer_for(
                    state.validated,
                    state.dependencies[i].provider,
                    state.dependencies[i].addr,
                )
}

pub closed spec fn promoted_offer_unique_per_owner_addr(state: EngineStateCore) -> bool {
    forall |i: int, j: int|
        0 <= i < state.validated.len() && 0 <= j < state.validated.len() && i != j ==>
            !(#[trigger] state.validated[i] == #[trigger] state.validated[j]
                || state.validated[i].owner == state.validated[j].owner
                && state.validated[i].addr == state.validated[j].addr)
}

pub closed spec fn engine_invariant(state: EngineStateCore) -> bool {
    validated_offer_provenance(state)
        && dependency_provenance(state)
        && promoted_offer_unique_per_owner_addr(state)
}

pub proof fn contains_id_push_preserves_existing(
    ids: Seq<EngineIdCore>,
    id: EngineIdCore,
    pushed: EngineIdCore,
)
    requires
        contains_id(ids, id),
    ensures
        contains_id(ids.push(pushed), id),
{
    let i = choose |i: int| 0 <= i < ids.len() && ids[i] == id;
    assert(ids.push(pushed)[i] == ids[i]);
}

pub proof fn asserted_offer_push_preserves_existing(
    asserted: Seq<EngineEdgeCore>,
    owner: EngineIdCore,
    addr: EngineAddrCore,
    pushed: EngineEdgeCore,
)
    requires
        asserted_offer_for(asserted, owner, addr),
    ensures
        asserted_offer_for(asserted.push(pushed), owner, addr),
{
    let i = choose |i: int|
        0 <= i < asserted.len()
            && asserted[i].owner == owner
            && asserted[i].addr == addr
            && asserted[i].kind == EngineEdgeKindCore::Offer;
    assert(asserted.push(pushed)[i] == asserted[i]);
}

pub proof fn validated_offer_push_adds_offer(
    validated: Seq<EngineValidatedOfferCore>,
    owner: EngineIdCore,
    addr: EngineAddrCore,
)
    ensures
        validated_offer_for(validated.push(EngineValidatedOfferCore { owner, addr }), owner, addr),
{
    let i = validated.len() as int;
    assert(validated.push(EngineValidatedOfferCore { owner, addr })[i] == EngineValidatedOfferCore { owner, addr });
}

pub proof fn validated_offer_push_preserves_existing(
    validated: Seq<EngineValidatedOfferCore>,
    owner: EngineIdCore,
    addr: EngineAddrCore,
    pushed: EngineValidatedOfferCore,
)
    requires
        validated_offer_for(validated, owner, addr),
    ensures
        validated_offer_for(validated.push(pushed), owner, addr),
{
    let i = choose |i: int| 0 <= i < validated.len() && validated[i].owner == owner && validated[i].addr == addr;
    assert(validated.push(pushed)[i] == validated[i]);
}

pub proof fn dependency_push_preserves_existing(
    dependencies: Seq<EngineDependencyCore>,
    consumer: EngineIdCore,
    provider: EngineIdCore,
    addr: EngineAddrCore,
    pushed: EngineDependencyCore,
)
    requires
        dependency_edge_for(dependencies, consumer, provider, addr),
    ensures
        dependency_edge_for(dependencies.push(pushed), consumer, provider, addr),
{
    let i = choose |i: int|
        0 <= i < dependencies.len()
            && dependencies[i].consumer == consumer
            && dependencies[i].provider == provider
            && dependencies[i].addr == addr;
    assert(dependencies.push(pushed)[i] == dependencies[i]);
}

pub proof fn dependency_push_adds_dependency(
    dependencies: Seq<EngineDependencyCore>,
    consumer: EngineIdCore,
    provider: EngineIdCore,
    addr: EngineAddrCore,
)
    ensures
        dependency_edge_for(
            dependencies.push(EngineDependencyCore { consumer, provider, addr }),
            consumer,
            provider,
            addr,
        ),
{
    let i = dependencies.len() as int;
    assert(dependencies.push(EngineDependencyCore { consumer, provider, addr })[i]
        == EngineDependencyCore { consumer, provider, addr });
}

pub closed spec fn empty_engine_state() -> EngineStateCore {
    EngineStateCore {
        admitted: Seq::empty(),
        asserted: Seq::empty(),
        valid: Seq::empty(),
        validated: Seq::empty(),
        dependencies: Seq::empty(),
        to_admit: Seq::empty(),
        to_project: Seq::empty(),
        need_queries: Seq::empty(),
        offer_queries: Seq::empty(),
    }
}

pub closed spec fn state_enqueue_admit(
    state: EngineStateCore,
    id: EngineIdCore,
) -> EngineStateCore {
    EngineStateCore {
        admitted: state.admitted,
        asserted: state.asserted,
        valid: state.valid,
        validated: state.validated,
        dependencies: state.dependencies,
        to_admit: state.to_admit.push(id),
        to_project: state.to_project,
        need_queries: state.need_queries,
        offer_queries: state.offer_queries,
    }
}

pub closed spec fn state_admit_canonical_fact(
    state: EngineStateCore,
    id: EngineIdCore,
) -> EngineStateCore {
    EngineStateCore {
        admitted: state.admitted.push(id),
        asserted: state.asserted,
        valid: state.valid,
        validated: state.validated,
        dependencies: state.dependencies,
        to_admit: state.to_admit,
        to_project: state.to_project.push(id),
        need_queries: state.need_queries,
        offer_queries: state.offer_queries,
    }
}

pub closed spec fn state_index_asserted_edge(
    state: EngineStateCore,
    edge: EngineEdgeCore,
) -> EngineStateCore {
    EngineStateCore {
        admitted: state.admitted,
        asserted: state.asserted.push(edge),
        valid: state.valid,
        validated: state.validated,
        dependencies: state.dependencies,
        to_admit: state.to_admit,
        to_project: state.to_project,
        need_queries: if edge.kind == EngineEdgeKindCore::Need {
            state.need_queries.push(edge.addr)
        } else {
            state.need_queries
        },
        offer_queries: state.offer_queries,
    }
}

pub closed spec fn state_query_result_enqueue(
    state: EngineStateCore,
    id: EngineIdCore,
) -> EngineStateCore {
    EngineStateCore {
        admitted: state.admitted,
        asserted: state.asserted,
        valid: state.valid,
        validated: state.validated,
        dependencies: state.dependencies,
        to_admit: state.to_admit.push(id),
        to_project: state.to_project.push(id),
        need_queries: state.need_queries,
        offer_queries: state.offer_queries,
    }
}

pub closed spec fn state_project_valid(
    state: EngineStateCore,
    id: EngineIdCore,
) -> EngineStateCore {
    EngineStateCore {
        admitted: state.admitted,
        asserted: state.asserted,
        valid: state.valid.push(id),
        validated: state.validated,
        dependencies: state.dependencies,
        to_admit: state.to_admit,
        to_project: state.to_project,
        need_queries: state.need_queries,
        offer_queries: state.offer_queries,
    }
}

pub closed spec fn state_promote_offer(
    state: EngineStateCore,
    owner: EngineIdCore,
    addr: EngineAddrCore,
) -> EngineStateCore {
    EngineStateCore {
        admitted: state.admitted,
        asserted: state.asserted,
        valid: state.valid,
        validated: state.validated.push(EngineValidatedOfferCore { owner, addr }),
        dependencies: state.dependencies,
        to_admit: state.to_admit,
        to_project: state.to_project,
        need_queries: state.need_queries,
        offer_queries: state.offer_queries.push(addr),
    }
}

pub closed spec fn state_record_dependency(
    state: EngineStateCore,
    consumer: EngineIdCore,
    provider: EngineIdCore,
    addr: EngineAddrCore,
) -> EngineStateCore {
    EngineStateCore {
        admitted: state.admitted,
        asserted: state.asserted,
        valid: state.valid,
        validated: state.validated,
        dependencies: state.dependencies.push(EngineDependencyCore { consumer, provider, addr }),
        to_admit: state.to_admit,
        to_project: state.to_project,
        need_queries: state.need_queries,
        offer_queries: state.offer_queries,
    }
}

pub closed spec fn state_emit_raw_fact(
    state: EngineStateCore,
    id: EngineIdCore,
) -> EngineStateCore {
    state_enqueue_admit(state, id)
}

pub closed spec fn transition_precondition(
    state: EngineStateCore,
    transition: EngineTransitionCore,
) -> bool {
    match transition {
        EngineTransitionCore::PromoteOffer(owner, addr) => {
            contains_id(state.valid, owner)
                && asserted_offer_for(state.asserted, owner, addr)
                && !validated_offer_for(state.validated, owner, addr)
        }
        EngineTransitionCore::RecordDependency(consumer, provider, addr) => {
            contains_id(state.valid, consumer)
                && contains_id(state.valid, provider)
                && validated_offer_for(state.validated, provider, addr)
                && !dependency_edge_for(state.dependencies, consumer, provider, addr)
        }
        _ => true,
    }
}

pub closed spec fn apply_transition(
    state: EngineStateCore,
    transition: EngineTransitionCore,
) -> EngineStateCore {
    match transition {
        EngineTransitionCore::EnqueueAdmit(id) => state_enqueue_admit(state, id),
        EngineTransitionCore::AdmitCanonicalFact(id) => state_admit_canonical_fact(state, id),
        EngineTransitionCore::IndexAssertedEdge(edge) => state_index_asserted_edge(state, edge),
        EngineTransitionCore::QueryResultEnqueue(id) => state_query_result_enqueue(state, id),
        EngineTransitionCore::ProjectValid(id) => state_project_valid(state, id),
        EngineTransitionCore::PromoteOffer(owner, addr) => state_promote_offer(state, owner, addr),
        EngineTransitionCore::RecordDependency(consumer, provider, addr) => {
            state_record_dependency(state, consumer, provider, addr)
        }
        EngineTransitionCore::EmitRawFact(id) => state_emit_raw_fact(state, id),
    }
}

pub closed spec fn transition_trace_preconditions(
    state: EngineStateCore,
    transitions: Seq<EngineTransitionCore>,
) -> bool
    decreases transitions.len(),
{
    if transitions.len() == 0 {
        true
    } else {
        let transition = transitions[0];
        transition_precondition(state, transition)
            && transition_trace_preconditions(
                apply_transition(state, transition),
                transitions.subrange(1, transitions.len() as int),
            )
    }
}

pub closed spec fn apply_transition_trace(
    state: EngineStateCore,
    transitions: Seq<EngineTransitionCore>,
) -> EngineStateCore
    decreases transitions.len(),
{
    if transitions.len() == 0 {
        state
    } else {
        let transition = transitions[0];
        apply_transition_trace(
            apply_transition(state, transition),
            transitions.subrange(1, transitions.len() as int),
        )
    }
}

pub proof fn empty_engine_state_satisfies_invariant()
    ensures
        engine_invariant(empty_engine_state()),
{
}

pub proof fn enqueue_admit_preserves_invariant(state: EngineStateCore, id: EngineIdCore)
    requires
        engine_invariant(state),
    ensures
        engine_invariant(state_enqueue_admit(state, id)),
{
}

pub proof fn admit_canonical_fact_preserves_invariant(state: EngineStateCore, id: EngineIdCore)
    requires
        engine_invariant(state),
    ensures
        engine_invariant(state_admit_canonical_fact(state, id)),
{
}

pub proof fn index_asserted_edge_preserves_invariant(state: EngineStateCore, edge: EngineEdgeCore)
    requires
        engine_invariant(state),
    ensures
        engine_invariant(state_index_asserted_edge(state, edge)),
{
    assert forall |i: int| 0 <= i < state.validated.len() implies
        contains_id(state_index_asserted_edge(state, edge).valid, #[trigger] state_index_asserted_edge(state, edge).validated[i].owner)
            && asserted_offer_for(
                state_index_asserted_edge(state, edge).asserted,
                state_index_asserted_edge(state, edge).validated[i].owner,
                state_index_asserted_edge(state, edge).validated[i].addr,
            )
    by {
        assert(contains_id(state.valid, state.validated[i].owner));
        assert(asserted_offer_for(state.asserted, state.validated[i].owner, state.validated[i].addr));
        asserted_offer_push_preserves_existing(
            state.asserted,
            state.validated[i].owner,
            state.validated[i].addr,
            edge,
        );
    }
    assert forall |i: int| 0 <= i < state.dependencies.len() implies
        contains_id(
            state_index_asserted_edge(state, edge).valid,
            #[trigger] state_index_asserted_edge(state, edge).dependencies[i].consumer,
        )
            && contains_id(
                state_index_asserted_edge(state, edge).valid,
                state_index_asserted_edge(state, edge).dependencies[i].provider,
            )
            && validated_offer_for(
                state_index_asserted_edge(state, edge).validated,
                state_index_asserted_edge(state, edge).dependencies[i].provider,
                state_index_asserted_edge(state, edge).dependencies[i].addr,
            )
    by {
        assert(state_index_asserted_edge(state, edge).dependencies[i] == state.dependencies[i]);
        assert(contains_id(state.valid, state.dependencies[i].consumer));
        assert(contains_id(state.valid, state.dependencies[i].provider));
        assert(validated_offer_for(
            state.validated,
            state.dependencies[i].provider,
            state.dependencies[i].addr,
        ));
    }
    assert forall |i: int, j: int|
        0 <= i < state_index_asserted_edge(state, edge).validated.len()
            && 0 <= j < state_index_asserted_edge(state, edge).validated.len()
            && i != j
        implies
            !(#[trigger] state_index_asserted_edge(state, edge).validated[i]
                == #[trigger] state_index_asserted_edge(state, edge).validated[j]
                || state_index_asserted_edge(state, edge).validated[i].owner
                    == state_index_asserted_edge(state, edge).validated[j].owner
                    && state_index_asserted_edge(state, edge).validated[i].addr
                        == state_index_asserted_edge(state, edge).validated[j].addr)
    by {
        assert(state_index_asserted_edge(state, edge).validated == state.validated);
        assert(promoted_offer_unique_per_owner_addr(state));
    }
}

pub proof fn query_result_enqueue_preserves_invariant(state: EngineStateCore, id: EngineIdCore)
    requires
        engine_invariant(state),
    ensures
        engine_invariant(state_query_result_enqueue(state, id)),
{
}

pub proof fn project_valid_preserves_invariant(state: EngineStateCore, id: EngineIdCore)
    requires
        engine_invariant(state),
    ensures
        engine_invariant(state_project_valid(state, id)),
{
    assert forall |i: int| 0 <= i < state.validated.len() implies
        contains_id(state_project_valid(state, id).valid, #[trigger] state_project_valid(state, id).validated[i].owner)
            && asserted_offer_for(
                state_project_valid(state, id).asserted,
                state_project_valid(state, id).validated[i].owner,
                state_project_valid(state, id).validated[i].addr,
            )
    by {
        assert(contains_id(state.valid, state.validated[i].owner));
        contains_id_push_preserves_existing(state.valid, state.validated[i].owner, id);
        assert(asserted_offer_for(state.asserted, state.validated[i].owner, state.validated[i].addr));
    }
    assert forall |i: int| 0 <= i < state.dependencies.len() implies
        contains_id(
            state_project_valid(state, id).valid,
            #[trigger] state_project_valid(state, id).dependencies[i].consumer,
        )
            && contains_id(
                state_project_valid(state, id).valid,
                state_project_valid(state, id).dependencies[i].provider,
            )
            && validated_offer_for(
                state_project_valid(state, id).validated,
                state_project_valid(state, id).dependencies[i].provider,
                state_project_valid(state, id).dependencies[i].addr,
            )
    by {
        assert(state_project_valid(state, id).dependencies[i] == state.dependencies[i]);
        assert(contains_id(state.valid, state.dependencies[i].consumer));
        contains_id_push_preserves_existing(state.valid, state.dependencies[i].consumer, id);
        assert(contains_id(state.valid, state.dependencies[i].provider));
        contains_id_push_preserves_existing(state.valid, state.dependencies[i].provider, id);
        assert(validated_offer_for(
            state.validated,
            state.dependencies[i].provider,
            state.dependencies[i].addr,
        ));
    }
    assert forall |i: int, j: int|
        0 <= i < state_project_valid(state, id).validated.len()
            && 0 <= j < state_project_valid(state, id).validated.len()
            && i != j
        implies
            !(#[trigger] state_project_valid(state, id).validated[i] == #[trigger] state_project_valid(state, id).validated[j]
                || state_project_valid(state, id).validated[i].owner
                    == state_project_valid(state, id).validated[j].owner
                    && state_project_valid(state, id).validated[i].addr
                        == state_project_valid(state, id).validated[j].addr)
    by {
        assert(state_project_valid(state, id).validated == state.validated);
        assert(promoted_offer_unique_per_owner_addr(state));
    }
}

pub proof fn promote_offer_preserves_invariant(
    state: EngineStateCore,
    owner: EngineIdCore,
    addr: EngineAddrCore,
)
    requires
        engine_invariant(state),
        contains_id(state.valid, owner),
        asserted_offer_for(state.asserted, owner, addr),
        !validated_offer_for(state.validated, owner, addr),
    ensures
        engine_invariant(state_promote_offer(state, owner, addr)),
{
    assert forall |i: int| 0 <= i < state.dependencies.len() implies
        contains_id(
            state_promote_offer(state, owner, addr).valid,
            #[trigger] state_promote_offer(state, owner, addr).dependencies[i].consumer,
        )
            && contains_id(
                state_promote_offer(state, owner, addr).valid,
                state_promote_offer(state, owner, addr).dependencies[i].provider,
            )
            && validated_offer_for(
                state_promote_offer(state, owner, addr).validated,
                state_promote_offer(state, owner, addr).dependencies[i].provider,
                state_promote_offer(state, owner, addr).dependencies[i].addr,
            )
    by {
        assert(state_promote_offer(state, owner, addr).dependencies[i] == state.dependencies[i]);
        assert(contains_id(state.valid, state.dependencies[i].consumer));
        assert(contains_id(state.valid, state.dependencies[i].provider));
        assert(validated_offer_for(
            state.validated,
            state.dependencies[i].provider,
            state.dependencies[i].addr,
        ));
        validated_offer_push_preserves_existing(
            state.validated,
            state.dependencies[i].provider,
            state.dependencies[i].addr,
            EngineValidatedOfferCore { owner, addr },
        );
    }
}

pub proof fn record_dependency_preserves_invariant(
    state: EngineStateCore,
    consumer: EngineIdCore,
    provider: EngineIdCore,
    addr: EngineAddrCore,
)
    requires
        engine_invariant(state),
        contains_id(state.valid, consumer),
        contains_id(state.valid, provider),
        validated_offer_for(state.validated, provider, addr),
        !dependency_edge_for(state.dependencies, consumer, provider, addr),
    ensures
        engine_invariant(state_record_dependency(state, consumer, provider, addr)),
{
    assert forall |i: int| 0 <= i < state_record_dependency(state, consumer, provider, addr).dependencies.len() implies
        contains_id(
            state_record_dependency(state, consumer, provider, addr).valid,
            #[trigger] state_record_dependency(state, consumer, provider, addr).dependencies[i].consumer,
        )
            && contains_id(
                state_record_dependency(state, consumer, provider, addr).valid,
                state_record_dependency(state, consumer, provider, addr).dependencies[i].provider,
            )
            && validated_offer_for(
                state_record_dependency(state, consumer, provider, addr).validated,
                state_record_dependency(state, consumer, provider, addr).dependencies[i].provider,
                state_record_dependency(state, consumer, provider, addr).dependencies[i].addr,
            )
    by {
        if i < state.dependencies.len() {
            assert(state_record_dependency(state, consumer, provider, addr).dependencies[i]
                == state.dependencies[i]);
            assert(contains_id(state.valid, state.dependencies[i].consumer));
            assert(contains_id(state.valid, state.dependencies[i].provider));
            assert(validated_offer_for(
                state.validated,
                state.dependencies[i].provider,
                state.dependencies[i].addr,
            ));
        } else {
            assert(i == state.dependencies.len());
            assert(state_record_dependency(state, consumer, provider, addr).dependencies[i]
                == EngineDependencyCore { consumer, provider, addr });
        }
    }
    dependency_push_adds_dependency(state.dependencies, consumer, provider, addr);
}

pub proof fn emitted_raw_fact_reenters_admission_queue(
    state: EngineStateCore,
    id: EngineIdCore,
)
    requires
        engine_invariant(state),
    ensures
        engine_invariant(state_emit_raw_fact(state, id)),
{
}

pub proof fn engine_single_transition_preserves_invariant(
    state: EngineStateCore,
    transition: EngineTransitionCore,
)
    requires
        engine_invariant(state),
        transition_precondition(state, transition),
    ensures
        engine_invariant(apply_transition(state, transition)),
{
    match transition {
        EngineTransitionCore::EnqueueAdmit(id) => {
            enqueue_admit_preserves_invariant(state, id);
        }
        EngineTransitionCore::AdmitCanonicalFact(id) => {
            admit_canonical_fact_preserves_invariant(state, id);
        }
        EngineTransitionCore::IndexAssertedEdge(edge) => {
            index_asserted_edge_preserves_invariant(state, edge);
        }
        EngineTransitionCore::QueryResultEnqueue(id) => {
            query_result_enqueue_preserves_invariant(state, id);
        }
        EngineTransitionCore::ProjectValid(id) => {
            project_valid_preserves_invariant(state, id);
        }
        EngineTransitionCore::PromoteOffer(owner, addr) => {
            promote_offer_preserves_invariant(state, owner, addr);
        }
        EngineTransitionCore::RecordDependency(consumer, provider, addr) => {
            record_dependency_preserves_invariant(state, consumer, provider, addr);
        }
        EngineTransitionCore::EmitRawFact(id) => {
            emitted_raw_fact_reenters_admission_queue(state, id);
        }
    }
}

pub proof fn engine_transition_trace_preserves_invariant(
    state: EngineStateCore,
    transitions: Seq<EngineTransitionCore>,
)
    requires
        engine_invariant(state),
        transition_trace_preconditions(state, transitions),
    ensures
        engine_invariant(apply_transition_trace(state, transitions)),
    decreases transitions.len(),
{
    if transitions.len() > 0 {
        let transition = transitions[0];
        let tail = transitions.subrange(1, transitions.len() as int);
        engine_single_transition_preserves_invariant(state, transition);
        engine_transition_trace_preserves_invariant(apply_transition(state, transition), tail);
    }
}

pub proof fn engine_transition_preserves_validated_context_provenance(
    state: EngineStateCore,
    owner: EngineIdCore,
    addr: EngineAddrCore,
)
    requires
        engine_invariant(state),
        contains_id(state.valid, owner),
        asserted_offer_for(state.asserted, owner, addr),
        !validated_offer_for(state.validated, owner, addr),
    ensures
        engine_invariant(state_promote_offer(state, owner, addr)),
        validated_offer_provenance(state_promote_offer(state, owner, addr)),
{
    promote_offer_preserves_invariant(state, owner, addr);
    assert(state_promote_offer(state, owner, addr).validated
        == state.validated.push(EngineValidatedOfferCore { owner, addr }));
    validated_offer_push_adds_offer(state.validated, owner, addr);
    let i = state.validated.len() as int;
    assert(0 <= i < state_promote_offer(state, owner, addr).validated.len());
    assert(state_promote_offer(state, owner, addr).validated[i]
        == EngineValidatedOfferCore { owner, addr });
    assert(validated_offer_for(state_promote_offer(state, owner, addr).validated, owner, addr));
}

pub proof fn engine_promotes_only_valid_owner_offers(
    state: EngineStateCore,
    owner: EngineIdCore,
    addr: EngineAddrCore,
)
    requires
        engine_invariant(state),
        contains_id(state.valid, owner),
        asserted_offer_for(state.asserted, owner, addr),
        !validated_offer_for(state.validated, owner, addr),
    ensures
        contains_id(state_promote_offer(state, owner, addr).valid, owner),
        asserted_offer_for(state_promote_offer(state, owner, addr).asserted, owner, addr),
        validated_offer_for(state_promote_offer(state, owner, addr).validated, owner, addr),
        engine_invariant(state_promote_offer(state, owner, addr)),
{
    promote_offer_preserves_invariant(state, owner, addr);
    assert(state_promote_offer(state, owner, addr).validated
        == state.validated.push(EngineValidatedOfferCore { owner, addr }));
    validated_offer_push_adds_offer(state.validated, owner, addr);
    let i = state.validated.len() as int;
    assert(0 <= i < state_promote_offer(state, owner, addr).validated.len());
    assert(state_promote_offer(state, owner, addr).validated[i]
        == EngineValidatedOfferCore { owner, addr });
    assert(validated_offer_for(state_promote_offer(state, owner, addr).validated, owner, addr));
}

pub proof fn engine_context_offers_have_valid_owners(
    state: EngineStateCore,
    i: int,
)
    requires
        engine_invariant(state),
        0 <= i < state.validated.len(),
    ensures
        contains_id(state.valid, state.validated[i].owner),
        asserted_offer_for(state.asserted, state.validated[i].owner, state.validated[i].addr),
{
}

pub proof fn engine_validated_offer_for_has_valid_owner(
    state: EngineStateCore,
    owner: EngineIdCore,
    addr: EngineAddrCore,
)
    requires
        engine_invariant(state),
        validated_offer_for(state.validated, owner, addr),
    ensures
        contains_id(state.valid, owner),
        asserted_offer_for(state.asserted, owner, addr),
{
    let i = choose |i: int|
        0 <= i < state.validated.len()
            && state.validated[i].owner == owner
            && state.validated[i].addr == addr;
    assert(0 <= i < state.validated.len());
    assert(state.validated[i].owner == owner);
    assert(state.validated[i].addr == addr);
    engine_context_offers_have_valid_owners(state, i);
}

pub proof fn engine_dependency_edge_has_valid_provider(
    state: EngineStateCore,
    consumer: EngineIdCore,
    provider: EngineIdCore,
    addr: EngineAddrCore,
)
    requires
        engine_invariant(state),
        dependency_edge_for(state.dependencies, consumer, provider, addr),
    ensures
        contains_id(state.valid, consumer),
        contains_id(state.valid, provider),
        validated_offer_for(state.validated, provider, addr),
{
    let i = choose |i: int|
        0 <= i < state.dependencies.len()
            && state.dependencies[i].consumer == consumer
            && state.dependencies[i].provider == provider
            && state.dependencies[i].addr == addr;
    assert(0 <= i < state.dependencies.len());
    assert(state.dependencies[i].consumer == consumer);
    assert(state.dependencies[i].provider == provider);
    assert(state.dependencies[i].addr == addr);
}

pub closed spec fn runtime_fact_id_eq(left: [u8; 32], right: [u8; 32]) -> bool {
    left[0] == right[0] && left[1] == right[1] && left[2] == right[2] && left[3] == right[3]
        && left[4] == right[4] && left[5] == right[5] && left[6] == right[6]
        && left[7] == right[7] && left[8] == right[8] && left[9] == right[9]
        && left[10] == right[10] && left[11] == right[11] && left[12] == right[12]
        && left[13] == right[13] && left[14] == right[14] && left[15] == right[15]
        && left[16] == right[16] && left[17] == right[17] && left[18] == right[18]
        && left[19] == right[19] && left[20] == right[20] && left[21] == right[21]
        && left[22] == right[22] && left[23] == right[23] && left[24] == right[24]
        && left[25] == right[25] && left[26] == right[26] && left[27] == right[27]
        && left[28] == right[28] && left[29] == right[29] && left[30] == right[30]
        && left[31] == right[31]
}

pub fn runtime_fact_id_eq_core(left: [u8; 32], right: [u8; 32]) -> (equal: bool)
    ensures
        equal == runtime_fact_id_eq(left, right),
{
    left[0] == right[0] && left[1] == right[1] && left[2] == right[2] && left[3] == right[3]
        && left[4] == right[4] && left[5] == right[5] && left[6] == right[6]
        && left[7] == right[7] && left[8] == right[8] && left[9] == right[9]
        && left[10] == right[10] && left[11] == right[11] && left[12] == right[12]
        && left[13] == right[13] && left[14] == right[14] && left[15] == right[15]
        && left[16] == right[16] && left[17] == right[17] && left[18] == right[18]
        && left[19] == right[19] && left[20] == right[20] && left[21] == right[21]
        && left[22] == right[22] && left[23] == right[23] && left[24] == right[24]
        && left[25] == right[25] && left[26] == right[26] && left[27] == right[27]
        && left[28] == right[28] && left[29] == right[29] && left[30] == right[30]
        && left[31] == right[31]
}

pub closed spec fn runtime_projector_update_owner_allowed(
    projected_id: [u8; 32],
    update_owner: [u8; 32],
) -> bool {
    runtime_fact_id_eq(update_owner, projected_id)
}

pub fn runtime_projector_update_owner_gate_core(
    projected_id: [u8; 32],
    update_owner: [u8; 32],
) -> (allowed: bool)
    ensures
        allowed == runtime_projector_update_owner_allowed(projected_id, update_owner),
{
    runtime_fact_id_eq_core(update_owner, projected_id)
}

pub closed spec fn runtime_id_seq_contains(ids: Seq<[u8; 32]>, id: [u8; 32]) -> bool {
    exists |i: int| 0 <= i < ids.len() && runtime_fact_id_eq(ids[i], id)
}

pub proof fn runtime_fact_id_eq_reflexive(id: [u8; 32])
    ensures
        runtime_fact_id_eq(id, id),
{
}

pub proof fn runtime_fact_id_eq_transitive(left: [u8; 32], mid: [u8; 32], right: [u8; 32])
    requires
        runtime_fact_id_eq(left, mid),
        runtime_fact_id_eq(mid, right),
    ensures
        runtime_fact_id_eq(left, right),
{
}

pub proof fn runtime_id_seq_push_contains(ids: Seq<[u8; 32]>, id: [u8; 32])
    ensures
        runtime_id_seq_contains(ids.push(id), id),
{
    let i = ids.len() as int;
    runtime_fact_id_eq_reflexive(id);
    assert(ids.push(id)[i] == id);
    assert(runtime_fact_id_eq(ids.push(id)[i], id));
}

#[allow(clippy::ptr_arg)]
pub fn runtime_queue_contains_id(queue: &Vec<[u8; 32]>, id: [u8; 32]) -> (found: bool)
    ensures
        found == runtime_id_seq_contains(queue@, id),
{
    let mut i: usize = 0;
    while i < queue.len()
        invariant
            0 <= i <= queue.len(),
            forall |j: int| 0 <= j < i ==> !runtime_fact_id_eq(queue@[j], id),
        decreases queue.len() - i,
    {
        if runtime_fact_id_eq_core(queue[i], id) {
            assert(runtime_fact_id_eq(queue@[i as int], id));
            return true;
        }
        i += 1;
    }
    false
}

pub fn runtime_enqueue_id_core(queue: Vec<[u8; 32]>, id: [u8; 32]) -> (out: Vec<[u8; 32]>)
    ensures
        runtime_id_seq_contains(out@, id),
        runtime_id_seq_contains(queue@, id) ==> out@ == queue@,
        !runtime_id_seq_contains(queue@, id) ==> out@ == queue@.push(id),
{
    if runtime_queue_contains_id(&queue, id) {
        queue
    } else {
        let mut out = queue;
        out.push(id);
        proof {
            runtime_id_seq_push_contains(queue@, id);
        }
        out
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EdgeAddr {
    pub role: crate::core::offer::Role,
    pub scope: crate::core::offer::Scope,
    pub key: crate::core::offer::Key,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RecordedDependency {
    pub consumer: [u8; 32],
    pub provider: [u8; 32],
    pub addr: EdgeAddr,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ValidityEntry {
    pub id: [u8; 32],
    pub validity: crate::core::typestate::Validity,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct PromotedOffer {
    pub owner: [u8; 32],
    pub addr: EdgeAddr,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RuntimeAssertedOffer {
    pub owner: [u8; 32],
    pub addr: EdgeAddr,
}

pub closed spec fn runtime_validity_is_valid(
    validity: crate::core::typestate::Validity,
) -> bool {
    match validity {
        crate::core::typestate::Validity::Valid => true,
        crate::core::typestate::Validity::Invalid => false,
    }
}

pub fn runtime_validity_is_valid_core(
    validity: crate::core::typestate::Validity,
) -> (is_valid: bool)
    ensures
        is_valid == runtime_validity_is_valid(validity),
{
    match validity {
        crate::core::typestate::Validity::Valid => true,
        crate::core::typestate::Validity::Invalid => false,
    }
}

pub closed spec fn runtime_edge_addr_eq(left: EdgeAddr, right: EdgeAddr) -> bool {
    crate::core::offer::role_eq(left.role, right.role)
        && crate::core::offer::scope_eq(left.scope, right.scope)
        && crate::core::offer::key_eq(left.key, right.key)
}

pub fn runtime_edge_addr_eq_core(left: EdgeAddr, right: EdgeAddr) -> (equal: bool)
    ensures
        equal == runtime_edge_addr_eq(left, right),
{
    crate::core::offer::role_eq_core(left.role, right.role)
        && crate::core::offer::scope_eq_core(left.scope, right.scope)
        && crate::core::offer::key_eq_core(left.key, right.key)
}

pub proof fn runtime_edge_addr_match_is_exact(left: EdgeAddr, right: EdgeAddr)
    ensures
        runtime_edge_addr_eq(left, right)
            == (
                crate::core::offer::role_eq(left.role, right.role)
                    && crate::core::offer::scope_eq(left.scope, right.scope)
                    && crate::core::offer::key_eq(left.key, right.key)
            ),
{
}

pub proof fn runtime_edge_addr_eq_reflexive(addr: EdgeAddr)
    ensures
        runtime_edge_addr_eq(addr, addr),
{
    crate::core::offer::match_address_atoms_exact(addr.role, addr.role, addr.key, addr.key);
    assert(crate::core::offer::role_eq(addr.role, addr.role));
    crate::core::offer::scope_eq_reflexive(addr.scope);
    assert(crate::core::offer::scope_eq(addr.scope, addr.scope));
    assert(crate::core::offer::key_eq(addr.key, addr.key));
}

pub proof fn runtime_edge_addr_eq_transitive(left: EdgeAddr, mid: EdgeAddr, right: EdgeAddr)
    requires
        runtime_edge_addr_eq(left, mid),
        runtime_edge_addr_eq(mid, right),
    ensures
        runtime_edge_addr_eq(left, right),
{
    crate::core::offer::match_address_atoms_exact(left.role, mid.role, left.key, mid.key);
    crate::core::offer::match_address_atoms_exact(mid.role, right.role, mid.key, right.key);
    crate::core::offer::match_address_atoms_exact(left.role, right.role, left.key, right.key);
    crate::core::offer::scope_eq_transitive(left.scope, mid.scope, right.scope);
    assert(crate::core::offer::role_eq(left.role, right.role));
    assert(crate::core::offer::scope_eq(left.scope, right.scope));
    assert(crate::core::offer::key_eq(left.key, right.key));
}

pub closed spec fn runtime_validated_offer_addr(
    offer: crate::core::offer::ValidatedOffer,
) -> EdgeAddr {
    EdgeAddr {
        role: offer.role,
        scope: offer.scope,
        key: offer.key,
    }
}

pub fn runtime_validated_offer_addr_core(
    offer: crate::core::offer::ValidatedOffer,
) -> (addr: EdgeAddr)
    ensures
        addr == runtime_validated_offer_addr(offer),
        addr.role == offer.role,
        addr.scope == offer.scope,
        addr.key == offer.key,
{
    EdgeAddr {
        role: offer.role,
        scope: offer.scope,
        key: offer.key,
    }
}

pub fn runtime_validated_offer_matches_addr_core(
    offer: crate::core::offer::ValidatedOffer,
    addr: EdgeAddr,
) -> (matches: bool)
    ensures
        matches == runtime_edge_addr_eq(runtime_validated_offer_addr(offer), addr),
{
    runtime_edge_addr_eq_core(runtime_validated_offer_addr_core(offer), addr)
}

pub closed spec fn runtime_validity_contains_valid(
    entries: Seq<ValidityEntry>,
    id: [u8; 32],
) -> bool {
    exists |i: int|
        0 <= i < entries.len()
            && runtime_fact_id_eq(entries[i].id, id)
            && runtime_validity_is_valid(entries[i].validity)
}

#[allow(clippy::ptr_arg)]
pub fn runtime_validity_contains_valid_core(
    entries: &Vec<ValidityEntry>,
    id: [u8; 32],
) -> (found: bool)
    ensures
        found == runtime_validity_contains_valid(entries@, id),
{
    let mut i: usize = 0;
    while i < entries.len()
        invariant
            0 <= i <= entries.len(),
            forall |j: int| 0 <= j < i ==>
                !(runtime_fact_id_eq(entries@[j].id, id)
                    && runtime_validity_is_valid(entries@[j].validity)),
        decreases entries.len() - i,
    {
        if runtime_fact_id_eq_core(entries[i].id, id)
            && runtime_validity_is_valid_core(entries[i].validity)
        {
            assert(runtime_fact_id_eq(entries@[i as int].id, id));
            return true;
        }
        i += 1;
    }
    false
}

pub closed spec fn runtime_validated_offer_for(
    validated: Seq<crate::core::offer::ValidatedOffer>,
    owner: [u8; 32],
    addr: EdgeAddr,
) -> bool {
    exists |i: int|
        0 <= i < validated.len()
            && runtime_fact_id_eq(validated[i].owner, owner)
            && runtime_edge_addr_eq(runtime_validated_offer_addr(validated[i]), addr)
}

#[allow(clippy::ptr_arg)]
pub fn runtime_validated_offer_for_core(
    validated: &Vec<crate::core::offer::ValidatedOffer>,
    owner: [u8; 32],
    addr: EdgeAddr,
) -> (found: bool)
    ensures
        found == runtime_validated_offer_for(validated@, owner, addr),
{
    let mut i: usize = 0;
    while i < validated.len()
        invariant
            0 <= i <= validated.len(),
            forall |j: int| 0 <= j < i ==>
                !(runtime_fact_id_eq(validated@[j].owner, owner)
                    && runtime_edge_addr_eq(runtime_validated_offer_addr(validated@[j]), addr)),
        decreases validated.len() - i,
    {
        if runtime_fact_id_eq_core(validated[i].owner, owner)
            && runtime_validated_offer_matches_addr_core(validated[i], addr)
        {
            assert(runtime_fact_id_eq(validated@[i as int].owner, owner));
            assert(runtime_edge_addr_eq(runtime_validated_offer_addr(validated@[i as int]), addr));
            return true;
        }
        i += 1;
    }
    false
}

pub closed spec fn runtime_asserted_offer_for(
    asserted: Seq<RuntimeAssertedOffer>,
    owner: [u8; 32],
    addr: EdgeAddr,
) -> bool {
    exists |i: int|
        0 <= i < asserted.len()
            && runtime_fact_id_eq(asserted[i].owner, owner)
            && runtime_edge_addr_eq(asserted[i].addr, addr)
}

#[allow(clippy::ptr_arg)]
pub fn runtime_asserted_offer_for_core(
    asserted: &Vec<RuntimeAssertedOffer>,
    owner: [u8; 32],
    addr: EdgeAddr,
) -> (found: bool)
    ensures
        found == runtime_asserted_offer_for(asserted@, owner, addr),
{
    let mut i: usize = 0;
    while i < asserted.len()
        invariant
            0 <= i <= asserted.len(),
            forall |j: int| 0 <= j < i ==>
                !(runtime_fact_id_eq(asserted@[j].owner, owner)
                    && runtime_edge_addr_eq(asserted@[j].addr, addr)),
        decreases asserted.len() - i,
    {
        if runtime_fact_id_eq_core(asserted[i].owner, owner)
            && runtime_edge_addr_eq_core(asserted[i].addr, addr)
        {
            assert(runtime_fact_id_eq(asserted@[i as int].owner, owner));
            assert(runtime_edge_addr_eq(asserted@[i as int].addr, addr));
            return true;
        }
        i += 1;
    }
    false
}

pub closed spec fn runtime_validated_offers_have_valid_owners(
    validity: Seq<ValidityEntry>,
    validated: Seq<crate::core::offer::ValidatedOffer>,
) -> bool {
    forall |i: int|
        0 <= i < validated.len() ==>
            runtime_validity_contains_valid(validity, #[trigger] validated[i].owner)
}

pub proof fn runtime_validated_offer_for_has_valid_owner(
    validity: Seq<ValidityEntry>,
    validated: Seq<crate::core::offer::ValidatedOffer>,
    owner: [u8; 32],
    addr: EdgeAddr,
)
    requires
        runtime_validated_offers_have_valid_owners(validity, validated),
        runtime_validated_offer_for(validated, owner, addr),
    ensures
        runtime_validity_contains_valid(validity, owner),
{
    let i = choose |i: int|
        0 <= i < validated.len()
            && runtime_fact_id_eq(validated[i].owner, owner)
            && runtime_edge_addr_eq(runtime_validated_offer_addr(validated[i]), addr);
    assert(runtime_validity_contains_valid(validity, validated[i].owner));
    assert(runtime_fact_id_eq(validated[i].owner, owner));
}

pub closed spec fn runtime_validated_offer_has_origin(
    asserted: Seq<RuntimeAssertedOffer>,
    validity: Seq<ValidityEntry>,
    offer: crate::core::offer::ValidatedOffer,
) -> bool {
    runtime_validity_contains_valid(validity, offer.owner)
        && runtime_asserted_offer_for(asserted, offer.owner, runtime_validated_offer_addr(offer))
}

pub closed spec fn runtime_validated_offer_origin_provenance(
    asserted: Seq<RuntimeAssertedOffer>,
    validity: Seq<ValidityEntry>,
    validated: Seq<crate::core::offer::ValidatedOffer>,
) -> bool {
    forall |i: int|
        0 <= i < validated.len() ==>
            runtime_validated_offer_has_origin(asserted, validity, #[trigger] validated[i])
}

#[allow(clippy::ptr_arg)]
pub fn runtime_validated_offer_origin_provenance_core(
    asserted: &Vec<RuntimeAssertedOffer>,
    validity: &Vec<ValidityEntry>,
    validated: &Vec<crate::core::offer::ValidatedOffer>,
) -> (holds: bool)
    ensures
        holds == runtime_validated_offer_origin_provenance(asserted@, validity@, validated@),
{
    let mut i: usize = 0;
    while i < validated.len()
        invariant
            0 <= i <= validated.len(),
            forall |j: int| 0 <= j < i ==>
                runtime_validated_offer_has_origin(asserted@, validity@, validated@[j]),
        decreases validated.len() - i,
    {
        let offer = validated[i];
        let addr = runtime_validated_offer_addr_core(offer);
        let has_valid_owner = runtime_validity_contains_valid_core(validity, offer.owner);
        let has_asserted_offer = runtime_asserted_offer_for_core(asserted, offer.owner, addr);
        if !(has_valid_owner && has_asserted_offer) {
            assert(!runtime_validated_offer_has_origin(asserted@, validity@, validated@[i as int]));
            return false;
        }
        assert(runtime_validated_offer_has_origin(asserted@, validity@, validated@[i as int]));
        i += 1;
    }
    true
}

pub proof fn runtime_validity_contains_valid_by_eq(
    entries: Seq<ValidityEntry>,
    known: [u8; 32],
    target: [u8; 32],
)
    requires
        runtime_validity_contains_valid(entries, known),
        runtime_fact_id_eq(known, target),
    ensures
        runtime_validity_contains_valid(entries, target),
{
    let i = choose |i: int|
        0 <= i < entries.len()
            && runtime_fact_id_eq(entries[i].id, known)
            && runtime_validity_is_valid(entries[i].validity);
    runtime_fact_id_eq_transitive(entries[i].id, known, target);
}

pub proof fn runtime_validated_offer_for_by_eq(
    validated: Seq<crate::core::offer::ValidatedOffer>,
    known_owner: [u8; 32],
    known_addr: EdgeAddr,
    target_owner: [u8; 32],
    target_addr: EdgeAddr,
)
    requires
        runtime_validated_offer_for(validated, known_owner, known_addr),
        runtime_fact_id_eq(known_owner, target_owner),
        runtime_edge_addr_eq(known_addr, target_addr),
    ensures
        runtime_validated_offer_for(validated, target_owner, target_addr),
{
    let i = choose |i: int|
        0 <= i < validated.len()
            && runtime_fact_id_eq(validated[i].owner, known_owner)
            && runtime_edge_addr_eq(runtime_validated_offer_addr(validated[i]), known_addr);
    runtime_fact_id_eq_transitive(validated[i].owner, known_owner, target_owner);
    runtime_edge_addr_eq_transitive(runtime_validated_offer_addr(validated[i]), known_addr, target_addr);
}

pub closed spec fn runtime_dependency_for(
    dependencies: Seq<RecordedDependency>,
    consumer: [u8; 32],
    provider: [u8; 32],
    addr: EdgeAddr,
) -> bool {
    exists |i: int|
        0 <= i < dependencies.len()
            && runtime_fact_id_eq(dependencies[i].consumer, consumer)
            && runtime_fact_id_eq(dependencies[i].provider, provider)
            && runtime_edge_addr_eq(dependencies[i].addr, addr)
}

pub closed spec fn runtime_dependency_provenance(
    validity: Seq<ValidityEntry>,
    validated: Seq<crate::core::offer::ValidatedOffer>,
    dependencies: Seq<RecordedDependency>,
) -> bool {
    forall |i: int|
        0 <= i < dependencies.len() ==>
            runtime_validity_contains_valid(validity, #[trigger] dependencies[i].consumer)
                && runtime_validity_contains_valid(validity, dependencies[i].provider)
                && runtime_validated_offer_for(
                    validated,
                    dependencies[i].provider,
                    dependencies[i].addr,
                )
}

pub proof fn runtime_dependency_has_valid_provider(
    validity: Seq<ValidityEntry>,
    validated: Seq<crate::core::offer::ValidatedOffer>,
    dependencies: Seq<RecordedDependency>,
    consumer: [u8; 32],
    provider: [u8; 32],
    addr: EdgeAddr,
)
    requires
        runtime_dependency_provenance(validity, validated, dependencies),
        runtime_dependency_for(dependencies, consumer, provider, addr),
    ensures
        runtime_validity_contains_valid(validity, consumer),
        runtime_validity_contains_valid(validity, provider),
        runtime_validated_offer_for(validated, provider, addr),
{
    let i = choose |i: int|
        0 <= i < dependencies.len()
            && runtime_fact_id_eq(dependencies[i].consumer, consumer)
            && runtime_fact_id_eq(dependencies[i].provider, provider)
            && runtime_edge_addr_eq(dependencies[i].addr, addr);
    assert(runtime_validity_contains_valid(validity, dependencies[i].consumer));
    assert(runtime_validity_contains_valid(validity, dependencies[i].provider));
    assert(runtime_validated_offer_for(validated, dependencies[i].provider, dependencies[i].addr));
    runtime_validity_contains_valid_by_eq(validity, dependencies[i].consumer, consumer);
    runtime_validity_contains_valid_by_eq(validity, dependencies[i].provider, provider);
    runtime_validated_offer_for_by_eq(
        validated,
        dependencies[i].provider,
        dependencies[i].addr,
        provider,
        addr,
    );
}

pub fn runtime_dependency_eq_core(
    left: RecordedDependency,
    right: RecordedDependency,
) -> (equal: bool)
    ensures
        equal == (
            runtime_fact_id_eq(left.consumer, right.consumer)
                && runtime_fact_id_eq(left.provider, right.provider)
                && runtime_edge_addr_eq(left.addr, right.addr)
        ),
{
    runtime_fact_id_eq_core(left.consumer, right.consumer)
        && runtime_fact_id_eq_core(left.provider, right.provider)
        && runtime_edge_addr_eq_core(left.addr, right.addr)
}

#[allow(clippy::ptr_arg)]
pub fn runtime_dependency_contains_core(
    dependencies: &Vec<RecordedDependency>,
    dep: RecordedDependency,
) -> (found: bool)
    ensures
        found == runtime_dependency_for(dependencies@, dep.consumer, dep.provider, dep.addr),
{
    let mut i: usize = 0;
    while i < dependencies.len()
        invariant
            0 <= i <= dependencies.len(),
            forall |j: int| 0 <= j < i ==>
                !(
                    runtime_fact_id_eq(dependencies@[j].consumer, dep.consumer)
                        && runtime_fact_id_eq(dependencies@[j].provider, dep.provider)
                        && runtime_edge_addr_eq(dependencies@[j].addr, dep.addr)
                ),
        decreases dependencies.len() - i,
    {
        if runtime_dependency_eq_core(dependencies[i], dep) {
            assert(runtime_fact_id_eq(dependencies@[i as int].consumer, dep.consumer));
            assert(runtime_fact_id_eq(dependencies@[i as int].provider, dep.provider));
            assert(runtime_edge_addr_eq(dependencies@[i as int].addr, dep.addr));
            return true;
        }
        i += 1;
    }
    false
}

#[allow(clippy::ptr_arg)]
pub fn runtime_dependency_provenance_core(
    validity: &Vec<ValidityEntry>,
    validated: &Vec<crate::core::offer::ValidatedOffer>,
    dependencies: &Vec<RecordedDependency>,
) -> (holds: bool)
    ensures
        holds == runtime_dependency_provenance(validity@, validated@, dependencies@),
{
    let mut i: usize = 0;
    while i < dependencies.len()
        invariant
            0 <= i <= dependencies.len(),
            forall |j: int| 0 <= j < i ==>
                runtime_validity_contains_valid(validity@, dependencies@[j].consumer)
                    && runtime_validity_contains_valid(validity@, dependencies@[j].provider)
                    && runtime_validated_offer_for(
                        validated@,
                        dependencies@[j].provider,
                        dependencies@[j].addr,
                    ),
        decreases dependencies.len() - i,
    {
        let dep = dependencies[i];
        let consumer_valid = runtime_validity_contains_valid_core(validity, dep.consumer);
        let provider_valid = runtime_validity_contains_valid_core(validity, dep.provider);
        let provider_offer = runtime_validated_offer_for_core(validated, dep.provider, dep.addr);
        if !(consumer_valid && provider_valid && provider_offer) {
            assert(!(
                runtime_validity_contains_valid(validity@, dependencies@[i as int].consumer)
                    && runtime_validity_contains_valid(validity@, dependencies@[i as int].provider)
                    && runtime_validated_offer_for(
                        validated@,
                        dependencies@[i as int].provider,
                        dependencies@[i as int].addr,
                    )
            ));
            return false;
        }
        assert(
            runtime_validity_contains_valid(validity@, dependencies@[i as int].consumer)
                && runtime_validity_contains_valid(validity@, dependencies@[i as int].provider)
                && runtime_validated_offer_for(
                    validated@,
                    dependencies@[i as int].provider,
                    dependencies@[i as int].addr,
                )
        );
        i += 1;
    }
    true
}

pub fn runtime_record_dependency_core(
    dependencies: Vec<RecordedDependency>,
    dep: RecordedDependency,
) -> (out: Vec<RecordedDependency>)
    ensures
        runtime_dependency_for(out@, dep.consumer, dep.provider, dep.addr),
        runtime_dependency_for(dependencies@, dep.consumer, dep.provider, dep.addr) ==> out@ == dependencies@,
        !runtime_dependency_for(dependencies@, dep.consumer, dep.provider, dep.addr) ==> out@ == dependencies@.push(dep),
{
    if runtime_dependency_contains_core(&dependencies, dep) {
        dependencies
    } else {
        let mut out = dependencies;
        out.push(dep);
        proof {
            let i = dependencies@.len() as int;
            assert(out@[i] == dep);
            runtime_fact_id_eq_reflexive(dep.consumer);
            runtime_fact_id_eq_reflexive(dep.provider);
            runtime_edge_addr_eq_reflexive(dep.addr);
        }
        out
    }
}

pub closed spec fn runtime_validated_offer_identity_eq(
    left: crate::core::offer::ValidatedOffer,
    right: crate::core::offer::ValidatedOffer,
) -> bool {
    runtime_fact_id_eq(left.owner, right.owner)
        && runtime_edge_addr_eq(runtime_validated_offer_addr(left), runtime_validated_offer_addr(right))
}

pub fn runtime_validated_offer_identity_eq_core(
    left: crate::core::offer::ValidatedOffer,
    right: crate::core::offer::ValidatedOffer,
) -> (equal: bool)
    ensures
        equal == runtime_validated_offer_identity_eq(left, right),
{
    runtime_fact_id_eq_core(left.owner, right.owner)
        && runtime_edge_addr_eq_core(
            runtime_validated_offer_addr_core(left),
            runtime_validated_offer_addr_core(right),
        )
}

pub closed spec fn runtime_validated_offers_unique(
    validated: Seq<crate::core::offer::ValidatedOffer>,
) -> bool {
    forall |i: int, j: int|
        0 <= i < j < validated.len() ==>
            !runtime_validated_offer_identity_eq(#[trigger] validated[i], #[trigger] validated[j])
}

#[allow(clippy::ptr_arg)]
pub fn runtime_validated_offers_unique_core(
    validated: &Vec<crate::core::offer::ValidatedOffer>,
) -> (unique: bool)
    ensures
        unique == runtime_validated_offers_unique(validated@),
{
    let mut i: usize = 0;
    while i < validated.len()
        invariant
            0 <= i <= validated.len(),
            forall |a: int, b: int| 0 <= a < b < i ==>
                !runtime_validated_offer_identity_eq(#[trigger] validated@[a], #[trigger] validated@[b]),
        decreases validated.len() - i,
    {
        let mut j: usize = 0;
        while j < i
            invariant
                0 <= j <= i < validated.len(),
                forall |a: int| 0 <= a < j ==>
                    !runtime_validated_offer_identity_eq(#[trigger] validated@[a], #[trigger] validated@[i as int]),
                forall |a: int, b: int| 0 <= a < b < i ==>
                    !runtime_validated_offer_identity_eq(#[trigger] validated@[a], #[trigger] validated@[b]),
            decreases i - j,
        {
            if runtime_validated_offer_identity_eq_core(validated[j], validated[i]) {
                assert(runtime_validated_offer_identity_eq(validated@[j as int], validated@[i as int]));
                assert(0 <= j as int && (j as int) < (i as int) && (i as int) < validated@.len());
                assert(!runtime_validated_offers_unique(validated@));
                return false;
            }
            assert(!runtime_validated_offer_identity_eq(validated@[j as int], validated@[i as int]));
            j += 1;
        }
        assert forall |a: int, b: int| 0 <= a < b < i + 1 implies
            !runtime_validated_offer_identity_eq(#[trigger] validated@[a], #[trigger] validated@[b])
        by {
            if b < i {
                assert(!runtime_validated_offer_identity_eq(validated@[a], validated@[b]));
            } else {
                assert(b == i);
                assert(a < i);
                assert(!runtime_validated_offer_identity_eq(validated@[a], validated@[i as int]));
            }
        }
        i += 1;
    }
    true
}

pub closed spec fn runtime_engine_invariant(
    asserted: Seq<RuntimeAssertedOffer>,
    validity: Seq<ValidityEntry>,
    validated: Seq<crate::core::offer::ValidatedOffer>,
    dependencies: Seq<RecordedDependency>,
) -> bool {
    runtime_validated_offer_origin_provenance(asserted, validity, validated)
        && runtime_dependency_provenance(validity, validated, dependencies)
        && runtime_validated_offers_unique(validated)
}

#[allow(clippy::ptr_arg)]
pub fn runtime_engine_invariant_holds_core(
    asserted: &Vec<RuntimeAssertedOffer>,
    validity: &Vec<ValidityEntry>,
    validated: &Vec<crate::core::offer::ValidatedOffer>,
    dependencies: &Vec<RecordedDependency>,
) -> (holds: bool)
    ensures
        holds == runtime_engine_invariant(asserted@, validity@, validated@, dependencies@),
{
    runtime_validated_offer_origin_provenance_core(asserted, validity, validated)
        && runtime_dependency_provenance_core(validity, validated, dependencies)
        && runtime_validated_offers_unique_core(validated)
}

pub closed spec fn runtime_promoted_offer_for(
    promoted: Seq<PromotedOffer>,
    owner: [u8; 32],
    addr: EdgeAddr,
) -> bool {
    exists |i: int|
        0 <= i < promoted.len()
            && runtime_fact_id_eq(promoted[i].owner, owner)
            && runtime_edge_addr_eq(promoted[i].addr, addr)
}

#[allow(clippy::ptr_arg)]
pub fn runtime_promoted_offer_contains_core(
    promoted: &Vec<PromotedOffer>,
    owner: [u8; 32],
    addr: EdgeAddr,
) -> (found: bool)
    ensures
        found == runtime_promoted_offer_for(promoted@, owner, addr),
{
    let mut i: usize = 0;
    while i < promoted.len()
        invariant
            0 <= i <= promoted.len(),
            forall |j: int| 0 <= j < i ==>
                !(runtime_fact_id_eq(promoted@[j].owner, owner)
                    && runtime_edge_addr_eq(promoted@[j].addr, addr)),
        decreases promoted.len() - i,
    {
        if runtime_fact_id_eq_core(promoted[i].owner, owner)
            && runtime_edge_addr_eq_core(promoted[i].addr, addr)
        {
            assert(runtime_fact_id_eq(promoted@[i as int].owner, owner));
            assert(runtime_edge_addr_eq(promoted@[i as int].addr, addr));
            return true;
        }
        i += 1;
    }
    false
}

pub fn runtime_promote_offer_key_core(
    promoted: Vec<PromotedOffer>,
    owner: [u8; 32],
    addr: EdgeAddr,
) -> (out: Vec<PromotedOffer>)
    ensures
        runtime_promoted_offer_for(out@, owner, addr),
        runtime_promoted_offer_for(promoted@, owner, addr) ==> out@ == promoted@,
        !runtime_promoted_offer_for(promoted@, owner, addr) ==> out@ == promoted@.push(PromotedOffer { owner, addr }),
{
    if runtime_promoted_offer_contains_core(&promoted, owner, addr) {
        promoted
    } else {
        let mut out = promoted;
        out.push(PromotedOffer { owner, addr });
        proof {
            let i = promoted@.len() as int;
            assert(out@[i] == PromotedOffer { owner, addr });
            runtime_fact_id_eq_reflexive(owner);
            runtime_edge_addr_eq_reflexive(addr);
        }
        out
    }
}

pub fn runtime_context_offer_allowed_core(
    validity: &Vec<ValidityEntry>,
    offer: crate::core::offer::ValidatedOffer,
    need_addr: EdgeAddr,
) -> (allowed: bool)
    ensures
        allowed == (
            runtime_validity_contains_valid(validity@, offer.owner)
                && runtime_edge_addr_eq(runtime_validated_offer_addr(offer), need_addr)
        ),
{
    runtime_validity_contains_valid_core(validity, offer.owner)
        && runtime_validated_offer_matches_addr_core(offer, need_addr)
}

} // verus!

impl EdgeAddr {
    fn from_offer<V>(offer: &Offer<V>) -> Self {
        Self {
            role: offer.role,
            scope: offer.scope,
            key: offer.key,
        }
    }

    fn from_validated_offer(offer: &ValidatedOffer) -> Self {
        Self {
            role: offer.role,
            scope: offer.scope,
            key: offer.key,
        }
    }
}

/// Durable lookup contract used by the in-memory engine. SQLite is one
/// implementation; the proof assumes this contract, not the SQL implementation.
pub trait Storage {
    fn load_fact(&self, id: &FactId) -> Result<Option<Vec<u8>>, String>;
    fn offerers_for(&self, addr: EdgeAddr) -> Result<Vec<FactId>, String>;
    fn needers_for(&self, addr: EdgeAddr) -> Result<Vec<FactId>, String>;
}

impl<T: Index + ?Sized> Storage for T {
    fn load_fact(&self, id: &FactId) -> Result<Option<Vec<u8>>, String> {
        Index::load_fact(self, id)
    }

    fn offerers_for(&self, addr: EdgeAddr) -> Result<Vec<FactId>, String> {
        self.offers_for_key(addr.role, addr.scope, &addr.key)
    }

    fn needers_for(&self, addr: EdgeAddr) -> Result<Vec<FactId>, String> {
        self.needs_for_key(addr.role, addr.scope, &addr.key)
    }
}

pub struct MemEntry<I> {
    pub id: FactId,
    pub item: I,
    pub edges: Vec<Offer<Asserted>>,
}

pub struct MemIndex<P: Projector> {
    entries: Vec<MemEntry<P::Item>>,
}

impl<P: Projector> Default for MemIndex<P> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
        }
    }
}

impl<P: Projector> MemIndex<P> {
    pub fn contains(&self, id: &FactId) -> bool {
        self.entries
            .iter()
            .any(|entry| runtime_fact_id_eq_core(entry.id, *id))
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    fn item(&self, id: &FactId) -> Option<&P::Item> {
        self.entries
            .iter()
            .find(|entry| runtime_fact_id_eq_core(entry.id, *id))
            .map(|entry| &entry.item)
    }

    fn edges(&self, id: &FactId) -> Option<&[Offer<Asserted>]> {
        self.entries
            .iter()
            .find(|entry| runtime_fact_id_eq_core(entry.id, *id))
            .map(|entry| entry.edges.as_slice())
    }

    fn insert(&mut self, id: FactId, item: P::Item, edges: Vec<Offer<Asserted>>) -> bool {
        if self.contains(&id) {
            return false;
        }
        self.entries.push(MemEntry { id, item, edges });
        true
    }

    fn offerers(&self, addr: EdgeAddr) -> Vec<FactId> {
        let mut ids = Vec::new();
        for entry in &self.entries {
            if entry.edges.iter().any(|edge| {
                edge.is_offer() && runtime_edge_addr_eq_core(EdgeAddr::from_offer(edge), addr)
            }) && !runtime_queue_contains_id(&ids, entry.id)
            {
                ids.push(entry.id);
            }
        }
        ids
    }

    fn needers(&self, addr: EdgeAddr) -> Vec<FactId> {
        let mut ids = Vec::new();
        for entry in &self.entries {
            if entry.edges.iter().any(|edge| {
                edge.is_need() && runtime_edge_addr_eq_core(EdgeAddr::from_offer(edge), addr)
            }) && !runtime_queue_contains_id(&ids, entry.id)
            {
                ids.push(entry.id);
            }
        }
        ids
    }
}

#[derive(Clone, Default)]
pub struct ValidityIndex {
    entries: Vec<ValidityEntry>,
}

impl ValidityIndex {
    pub fn is_valid(&self, id: &FactId) -> bool {
        runtime_validity_contains_valid_core(&self.entries, *id)
    }

    pub fn get(&self, id: &FactId) -> Option<&Validity> {
        self.entries
            .iter()
            .find(|entry| runtime_fact_id_eq_core(entry.id, *id))
            .map(|entry| &entry.validity)
    }

    pub(crate) fn insert(&mut self, id: FactId, validity: Validity) -> Option<Validity> {
        for entry in &mut self.entries {
            if runtime_fact_id_eq_core(entry.id, id) {
                let old = entry.validity;
                entry.validity = validity;
                return Some(old);
            }
        }
        self.entries.push(ValidityEntry { id, validity });
        None
    }

    pub fn contains_key(&self, id: &FactId) -> bool {
        self.entries
            .iter()
            .any(|entry| runtime_fact_id_eq_core(entry.id, *id))
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn iter(&self) -> impl Iterator<Item = (FactId, Validity)> + '_ {
        self.entries.iter().map(|entry| (entry.id, entry.validity))
    }

    pub fn keys(&self) -> impl Iterator<Item = FactId> + '_ {
        self.entries.iter().map(|entry| entry.id)
    }
}

pub struct EngineState<P: Projector> {
    pub mem: MemIndex<P>,
    projector_state: P::State,
    pub validity: ValidityIndex,
    validated: Vec<ValidatedOffer>,
    dependencies: Vec<RecordedDependency>,
    promoted_offers: Vec<PromotedOffer>,
    to_admit: Vec<FactId>,
    to_project: Vec<FactId>,
    need_queries: Vec<EdgeAddr>,
    offer_queries: Vec<EdgeAddr>,
}

impl<P: Projector> Default for EngineState<P> {
    fn default() -> Self {
        Self {
            mem: MemIndex::default(),
            projector_state: P::State::default(),
            validity: ValidityIndex::default(),
            validated: Vec::new(),
            dependencies: Vec::new(),
            promoted_offers: Vec::new(),
            to_admit: Vec::new(),
            to_project: Vec::new(),
            need_queries: Vec::new(),
            offer_queries: Vec::new(),
        }
    }
}

impl<P: Projector> EngineState<P>
where
    P::Item: Clone,
{
    pub fn new() -> Self {
        Self::default()
    }

    pub fn enqueue_admit(&mut self, id: FactId) {
        self.to_admit = runtime_enqueue_id_core(std::mem::take(&mut self.to_admit), id);
    }

    pub fn enqueue_project(&mut self, id: FactId) {
        self.to_project = runtime_enqueue_id_core(std::mem::take(&mut self.to_project), id);
    }

    pub fn pending_admit_len(&self) -> usize {
        self.to_admit.len()
    }

    pub fn pending_project_len(&self) -> usize {
        self.to_project.len()
    }

    pub fn pending_query_len(&self) -> usize {
        self.need_queries.len() + self.offer_queries.len()
    }

    pub(crate) fn projector_state(&self) -> &P::State {
        &self.projector_state
    }

    pub fn validated(&self) -> &[ValidatedOffer] {
        &self.validated
    }

    pub fn dependencies(&self) -> &[RecordedDependency] {
        &self.dependencies
    }

    pub fn runtime_invariant_holds(&self) -> bool {
        let asserted = self.runtime_asserted_offers();
        runtime_engine_invariant_holds_core(
            &asserted,
            &self.validity.entries,
            &self.validated,
            &self.dependencies,
        )
    }

    pub fn ensure_runtime_invariant(&self, phase: &str) -> Result<(), String> {
        if self.runtime_invariant_holds() {
            Ok(())
        } else {
            Err(format!("engine runtime invariant violated {phase}"))
        }
    }

    fn runtime_asserted_offers(&self) -> Vec<RuntimeAssertedOffer> {
        let mut asserted = Vec::new();
        for entry in &self.mem.entries {
            for edge in entry.edges.iter().filter(|edge| edge.is_offer()) {
                asserted.push(RuntimeAssertedOffer {
                    owner: entry.id,
                    addr: EdgeAddr::from_offer(edge),
                });
            }
        }
        asserted
    }

    /// Admit an already-decoded local item into memory. This is the non-storage
    /// path for facts that should not be written to durable storage by this pass.
    pub fn admit_item(&mut self, item: P::Item) -> FactId {
        let id = fact_id(&P::encode(&item));
        self.index_item(id, item);
        debug_assert!(self.runtime_invariant_holds());
        id
    }

    /// Load a content-addressed fact from storage, decode it, and index its
    /// asserted needs/offers in memory. This deliberately does not call
    /// `admit`: storage already owns the persisted bytes and asserted edge rows.
    pub fn admit_from_storage<S: Storage + ?Sized>(
        &mut self,
        id: FactId,
        storage: &S,
    ) -> Result<bool, String> {
        let bytes = storage.load_fact(&id)?;
        self.admit_loaded_fact(id, bytes)
    }

    pub fn admit_loaded_fact(
        &mut self,
        id: FactId,
        bytes: Option<Vec<u8>>,
    ) -> Result<bool, String> {
        if self.mem.contains(&id) {
            debug_assert!(self.runtime_invariant_holds());
            return Ok(false);
        }
        let Some(bytes) = bytes else {
            debug_assert!(self.runtime_invariant_holds());
            return Ok(false);
        };
        if !runtime_fact_id_eq_core(fact_id(&bytes), id) {
            return Err("storage returned bytes whose hash does not match id".to_string());
        }
        let item = P::decode(&bytes)?;
        if P::encode(&item) != bytes {
            return Err("storage returned non-canonical bytes".to_string());
        }
        self.index_item(id, item);
        debug_assert!(self.runtime_invariant_holds());
        Ok(true)
    }

    fn index_item(&mut self, id: FactId, item: P::Item) {
        let edges = P::extract(&item);
        if !self.mem.insert(id, item, edges.clone()) {
            self.enqueue_project_if_not_valid(id);
            debug_assert!(self.runtime_invariant_holds());
            return;
        }
        self.enqueue_project(id);
        for need in edges.iter().filter(|edge| edge.is_need()) {
            self.enqueue_need_query(EdgeAddr::from_offer(need));
        }
        debug_assert!(self.runtime_invariant_holds());
    }

    pub fn project_one(&mut self, id: FactId) -> Result<Option<Validity>, String> {
        if self.validity.get(&id) == Some(&Validity::Valid) {
            debug_assert!(self.runtime_invariant_holds());
            return Ok(Some(Validity::Valid));
        }
        let Some(item) = self.mem.item(&id).cloned() else {
            self.enqueue_admit(id);
            debug_assert!(self.runtime_invariant_holds());
            return Ok(None);
        };
        let Some(edges) = self.mem.edges(&id).map(|edges| edges.to_vec()) else {
            self.enqueue_admit(id);
            debug_assert!(self.runtime_invariant_holds());
            return Ok(None);
        };

        self.prepare_projection_needs(&edges);

        if !self.needs_satisfied(&edges) {
            self.validity.insert(id, Validity::Invalid);
            debug_assert!(self.runtime_invariant_holds());
            return Ok(Some(Validity::Invalid));
        }

        let admitted = Admitted::from_engine_memory(item, id);
        let interface = projector_interface_core();
        debug_assert!(!interface.project_has_storage);
        debug_assert!(!interface.project_has_clock);
        debug_assert!(!interface.project_has_socket);
        debug_assert!(!interface.project_has_state);
        debug_assert!(interface.project_reads_validated_context);
        debug_assert!(interface.project_updates_are_inert);
        let out = P::project(&admitted, self.collect(&edges));
        let ProjectOutcome {
            validity: effective_validity,
            emitted,
            updates,
        } = out;
        self.ensure_projector_updates_owned(id, &updates)?;

        self.validity.insert(id, effective_validity);
        self.apply_projector_updates(updates);

        if effective_validity == Validity::Valid {
            self.record_dependencies(id, &edges);
            self.promote_valid_offers_for(id, &edges);
        }

        if effective_validity == Validity::Valid {
            self.admit_emitted_facts(emitted)?;
        }

        debug_assert!(self.runtime_invariant_holds());
        Ok(Some(effective_validity))
    }

    pub fn has_pending_work(&self) -> bool {
        !self.to_admit.is_empty()
            || !self.to_project.is_empty()
            || !self.need_queries.is_empty()
            || !self.offer_queries.is_empty()
    }

    fn enqueue_need_query(&mut self, addr: EdgeAddr) {
        if !self
            .need_queries
            .iter()
            .any(|queued| runtime_edge_addr_eq_core(*queued, addr))
        {
            self.need_queries.push(addr);
        }
    }

    fn enqueue_offer_query(&mut self, addr: EdgeAddr) {
        if !self
            .offer_queries
            .iter()
            .any(|queued| runtime_edge_addr_eq_core(*queued, addr))
        {
            self.offer_queries.push(addr);
        }
    }

    fn enqueue_project_if_unseen(&mut self, id: FactId) {
        if !self.validity.contains_key(&id) {
            self.enqueue_project(id);
        }
    }

    fn enqueue_project_if_not_valid(&mut self, id: FactId) {
        if self.validity.get(&id) != Some(&Validity::Valid) {
            self.enqueue_project(id);
        }
    }

    pub(crate) fn pop_admit_request(&mut self) -> Option<FactId> {
        if self.to_admit.is_empty() {
            None
        } else {
            Some(self.to_admit.remove(0))
        }
    }

    pub(crate) fn pop_need_query_request(&mut self) -> Option<EdgeAddr> {
        if self.need_queries.is_empty() {
            None
        } else {
            Some(self.need_queries.remove(0))
        }
    }

    pub(crate) fn pop_project_request(&mut self) -> Option<FactId> {
        if self.to_project.is_empty() {
            None
        } else {
            Some(self.to_project.remove(0))
        }
    }

    pub(crate) fn pop_offer_query_request(&mut self) -> Option<EdgeAddr> {
        if self.offer_queries.is_empty() {
            None
        } else {
            Some(self.offer_queries.remove(0))
        }
    }

    pub(crate) fn enqueue_loaded_offerers(&mut self, ids: Vec<FactId>) {
        for id in ids {
            self.enqueue_admit(id);
            self.enqueue_project_if_unseen(id);
        }
    }

    pub(crate) fn enqueue_loaded_needers(&mut self, ids: Vec<FactId>) {
        for id in ids {
            self.enqueue_admit(id);
            self.enqueue_project_if_not_valid(id);
        }
    }

    fn has_validated_offer(&self, addr: EdgeAddr) -> bool {
        self.validated
            .iter()
            .any(|offer| runtime_context_offer_allowed_core(&self.validity.entries, *offer, addr))
    }

    fn needs_satisfied(&self, edges: &[Offer<Asserted>]) -> bool {
        edges
            .iter()
            .filter(|edge| edge.is_need())
            .all(|need| self.has_validated_offer(EdgeAddr::from_offer(need)))
    }

    fn prepare_projection_needs(&mut self, edges: &[Offer<Asserted>]) {
        for need in edges.iter().filter(|edge| edge.is_need()) {
            let addr = EdgeAddr::from_offer(need);
            for provider in self.mem.offerers(addr) {
                if !self.validity.contains_key(&provider) {
                    self.enqueue_project(provider);
                }
            }
            if !self.has_validated_offer(addr) {
                self.enqueue_need_query(addr);
            }
        }
    }

    fn ensure_projector_updates_owned(
        &self,
        projected_id: FactId,
        updates: &[P::Update],
    ) -> Result<(), String> {
        for update in updates {
            if !runtime_projector_update_owner_gate_core(projected_id, P::update_owner(update)) {
                return Err("projector returned state update for a different fact".to_string());
            }
        }
        Ok(())
    }

    fn apply_projector_updates(&mut self, updates: Vec<P::Update>) {
        for update in updates {
            P::apply_update(&mut self.projector_state, update);
        }
    }

    fn promote_valid_offers_for(&mut self, owner: FactId, edges: &[Offer<Asserted>]) {
        if !self.validity.is_valid(&owner) {
            return;
        }
        for offer in edges.iter().copied().filter(|edge| edge.is_offer()) {
            let addr = EdgeAddr::from_offer(&offer);
            if runtime_promoted_offer_contains_core(&self.promoted_offers, owner, addr) {
                continue;
            }
            self.promoted_offers = runtime_promote_offer_key_core(
                std::mem::take(&mut self.promoted_offers),
                owner,
                addr,
            );
            self.validated.push(offer.validate(owner));
            for needer in self.mem.needers(addr) {
                self.enqueue_project_if_not_valid(needer);
            }
            self.enqueue_offer_query(addr);
        }
    }

    fn admit_emitted_facts(
        &mut self,
        emitted: Vec<super::projector::EmittedFact>,
    ) -> Result<(), String> {
        for emitted in emitted {
            let id = fact_id(&emitted.bytes);
            let item = P::decode(&emitted.bytes)?;
            if P::encode(&item) != emitted.bytes {
                return Err("projector emitted non-canonical bytes".to_string());
            }
            self.index_item(id, item);
        }
        Ok(())
    }

    fn record_dependencies(&mut self, consumer: FactId, edges: &[Offer<Asserted>]) {
        if !self.validity.is_valid(&consumer) {
            return;
        }
        for need in edges.iter().filter(|edge| edge.is_need()) {
            let addr = EdgeAddr::from_offer(need);
            let providers: Vec<_> = self
                .validated
                .iter()
                .copied()
                .filter(|offer| {
                    runtime_edge_addr_eq_core(EdgeAddr::from_validated_offer(offer), addr)
                })
                .collect();
            for offer in providers {
                let provider = offer.owner();
                if !self.validity.is_valid(&provider) {
                    continue;
                }
                debug_assert!(runtime_edge_addr_eq_core(
                    EdgeAddr::from_validated_offer(&offer),
                    addr
                ));
                self.dependencies = runtime_record_dependency_core(
                    std::mem::take(&mut self.dependencies),
                    RecordedDependency {
                        consumer,
                        provider,
                        addr,
                    },
                );
            }
        }
    }

    fn collect(&self, edges: &[Offer<Asserted>]) -> Context {
        let mut offers = vec![];
        for need in edges.iter().filter(|edge| edge.is_need()) {
            let addr = EdgeAddr::from_offer(need);
            for vo in self.validated.iter().filter(|offer| {
                runtime_edge_addr_eq_core(EdgeAddr::from_validated_offer(offer), addr)
            }) {
                debug_assert!(runtime_promoted_offer_contains_core(
                    &self.promoted_offers,
                    vo.owner(),
                    EdgeAddr::from_validated_offer(vo)
                ));
                if runtime_context_offer_allowed_core(&self.validity.entries, *vo, addr) {
                    offers.push(*vo);
                }
            }
        }
        Context::from(offers)
    }
}

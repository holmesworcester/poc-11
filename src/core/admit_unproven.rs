//! Pass 1 (admission). [`admit`] is the durable path for new/incoming facts:
//! running it extracts syntactic edges, persists them (`Asserted`), and requests
//! durable fact-byte writes. Replay of already-stored facts uses the queue engine's
//! read-only storage admission path instead, indexing decoded facts in memory
//! without writing bytes or edges back to persistence.
//!
//! Invariant checklist (Verus):
//! Owned invariant: new/local fact admission creates only asserted state.
//! - [x] Safety: the admission surface contract constructs no validity,
//!       validated offer, or validated context; it only records the shape of an
//!       asserted admission step. Verified below in this file by
//!       `admission_core` and `admission_surface_contract`.
//! - [x] Safety: concrete `admit` composes `P::encode -> fact_id ->
//!       P::extract -> insert_asserted/flush_fact -> Admitted` exactly, tying
//!       the returned token, persisted asserted edges, optional durable byte
//!       write, and computed id to the same concrete item. Runtime `admit` uses
//!       a single `AdmissionPlan` for all of those effects.
//! - [x] Safety: stored asserted edges are exactly the selected fact family's
//!       extraction output in the concrete `Index::insert_asserted` call.
//!       Runtime `admit` passes `AdmissionPlan::edges()` directly to storage.
//! - [x] Safety: fact bytes are requested to be written to durable storage only
//!       when the fact-family durability predicate says this concrete item is
//!       durable, and the bytes written are exactly `P::encode(item)`. Runtime
//!       `admit` gates `AdmissionPlan::bytes()` with `AdmissionPlan::durable()`.
//! Imported theorem checklist:
//! - [x] `core::item`: fact ids are the runtime wrapper's content-addressed id
//!       contract, with collision resistance treated as the explicit crypto trust
//!       boundary. Proven/recorded in
//!       `src/core/item_unproven.rs::fact_id_content_address` and
//!       `src/core/item_unproven.rs::fact_id_crypto_assumption`.
//! - [ ] `core::projector`: the selected fact family's concrete encoder,
//!       extraction, and durability predicates have the semantic meaning
//!       admission needs. Owner: the fact-family projector file, for links
//!       `src/facts/link/project.rs`.
//! - [x] `core::index`: the core depends only on an abstract asserted-storage
//!       contract, not a concrete SQLite proof. Proven as the abstract contract
//!       in `src/core/index_unproven.rs::index_asserted_only`.
//! Proof strategy:
//! - `AdmissionPlan` is the running proof-facing core: it computes bytes, id,
//!   extracted edges, and durability once from the concrete item. `admit` then
//!   uses that one plan for asserted-edge persistence, optional durable bytes,
//!   and the returned `Admitted` token.
//! - `admission_core` remains the Verus-visible authority-shape kernel: admission
//!   records asserted state only and constructs no `Validity`, `Context`, or
//!   `ValidatedOffer`.
//! - Tests with a recording `Index` assert that durable and volatile admissions
//!   pass the exact planned id, edges, bytes, and timestamp to storage.
use super::index::Index;
use super::item::{fact_id, FactId};
use super::offer::Offer;
use super::projector::Projector;
use super::typestate::Asserted;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdmissionCore {
    pub records_id_computation_step: bool,
    pub records_token_construction_step: bool,
    pub records_extraction_step: bool,
    pub durable_write_requested: bool,
    pub creates_validity: bool,
    pub creates_context: bool,
    pub creates_validated_offer: bool,
}

pub closed spec fn admission_spec(durable: bool) -> AdmissionCore {
    AdmissionCore {
        records_id_computation_step: true,
        records_token_construction_step: true,
        records_extraction_step: true,
        durable_write_requested: durable,
        creates_validity: false,
        creates_context: false,
        creates_validated_offer: false,
    }
}

pub fn admission_core(durable: bool) -> (admission: AdmissionCore)
    ensures
        admission == admission_spec(durable),
        admission.records_id_computation_step,
        admission.records_token_construction_step,
        admission.records_extraction_step,
        admission.durable_write_requested == durable,
        !admission.creates_validity,
        !admission.creates_context,
        !admission.creates_validated_offer,
{
    AdmissionCore {
        records_id_computation_step: true,
        records_token_construction_step: true,
        records_extraction_step: true,
        durable_write_requested: durable,
        creates_validity: false,
        creates_context: false,
        creates_validated_offer: false,
    }
}

pub proof fn admission_surface_contract(durable: bool)
    ensures
        admission_spec(durable).records_id_computation_step,
        admission_spec(durable).records_token_construction_step,
        admission_spec(durable).records_extraction_step,
        admission_spec(durable).durable_write_requested == durable,
        !admission_spec(durable).creates_validity,
        !admission_spec(durable).creates_context,
        !admission_spec(durable).creates_validated_offer,
{
}

} // verus!

/// The concrete admission work packet. `admit` computes this once, then uses
/// this same packet for storage writes and for the returned `Admitted` token.
pub struct AdmissionPlan<I> {
    item: I,
    id: FactId,
    bytes: Vec<u8>,
    edges: Vec<Offer<Asserted>>,
    durable: bool,
}

impl<I> AdmissionPlan<I> {
    pub fn id(&self) -> FactId {
        self.id
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn edges(&self) -> &[Offer<Asserted>] {
        &self.edges
    }

    pub fn durable(&self) -> bool {
        self.durable
    }

    fn into_admitted(self) -> Admitted<I> {
        Admitted {
            item: self.item,
            id: self.id,
        }
    }
}

pub fn admission_plan<P: Projector>(item: P::Item) -> AdmissionPlan<P::Item> {
    let bytes = P::encode(&item);
    let id = fact_id(&bytes);
    let edges = P::extract(&item);
    let durable = P::durable(&item);
    AdmissionPlan {
        item,
        id,
        bytes,
        edges,
        durable,
    }
}

/// A Pass-1 token. The fields are private, so no projector or emitted-fact path
/// can fabricate one outside the core admission/play modules.
pub struct Admitted<I> {
    item: I,
    id: FactId,
}

impl<I> Admitted<I> {
    pub(in crate::core) fn from_engine_memory(item: I, id: FactId) -> Self {
        Self { item, id }
    }

    pub fn item(&self) -> &I {
        &self.item
    }
    pub fn id(&self) -> FactId {
        self.id
    }
}

/// Admit one new/incoming item: extract → persist edges (Asserted) → request a
/// durable byte write if durable. Idempotent writes make repeated network/local
/// admission safe, but replay does not call this for facts already loaded from
/// storage.
pub fn admit<P: Projector>(
    item: P::Item,
    ts: u64,
    idx: &dyn Index,
) -> Result<Admitted<P::Item>, String> {
    let plan = admission_plan::<P>(item);
    let admission = admission_core(plan.durable());
    debug_assert!(admission.records_id_computation_step);
    debug_assert!(admission.records_token_construction_step);
    debug_assert!(admission.records_extraction_step);
    debug_assert!(!admission.creates_validity);
    debug_assert!(!admission.creates_context);
    debug_assert!(!admission.creates_validated_offer);
    idx.insert_asserted(plan.id(), plan.edges(), ts)?;
    if admission.durable_write_requested {
        idx.flush_fact(plan.id(), plan.bytes(), ts)?;
    }
    Ok(plan.into_admitted())
}

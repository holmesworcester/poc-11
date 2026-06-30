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
//! - [ ] Safety: concrete `admit` composes `P::encode -> fact_id ->
//!       P::extract -> insert_asserted/flush_fact -> Admitted` exactly, tying
//!       the returned token, persisted asserted edges, optional durable byte
//!       write, and computed id to the same concrete item.
//! - [ ] Safety: stored asserted edges are exactly the selected fact family's
//!       extraction output in the concrete `Index::insert_asserted` call; the
//!       current `admission_core` boolean summary does not prove this runtime
//!       relation.
//! - [ ] Safety: fact bytes are requested to be written to durable storage only
//!       when the fact-family durability predicate says this concrete item is
//!       durable, and the bytes written are exactly `P::encode(item)`.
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
//! - Current proof status: `admission_core` is a directly called executable
//!   surface kernel. It records that admission is an asserted-state operation and
//!   that durable byte writes are controlled by a boolean durability input.
//! - Remaining proof work: move the concrete runtime sequence into a
//!   proof-facing core that `admit` calls with the actual encoded bytes, id,
//!   extracted edges, durability decision, and storage-write outcomes. Prove that
//!   the `Admitted` token and storage calls all refer to that same item/id pair.
//! - Keep this file's claim narrower until that composition proof exists:
//!   admission has no validated-state authority, but exact concrete storage
//!   effects are still open.
use super::index::Index;
use super::item::{fact_id, FactId};
use super::projector::Projector;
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
    let bytes = P::encode(&item);
    let id = fact_id(&bytes);
    let edges = P::extract(&item);
    let durable = P::durable(&item);
    let admission = admission_core(durable);
    debug_assert!(admission.records_id_computation_step);
    debug_assert!(admission.records_token_construction_step);
    debug_assert!(admission.records_extraction_step);
    debug_assert!(!admission.creates_validity);
    debug_assert!(!admission.creates_context);
    debug_assert!(!admission.creates_validated_offer);
    idx.insert_asserted(id, &edges, ts)?;
    if admission.durable_write_requested {
        idx.flush_fact(id, &bytes, ts)?;
    }
    Ok(Admitted { item, id })
}

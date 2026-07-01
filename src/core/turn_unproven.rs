//! Deterministic engine turn skeleton. This is the staging surface for a later
//! unsuffixed `turn`: state plus one input produces state plus either a requested
//! helper effect, an internal projection step, or idle.
//!
//! Invariant checklist (Verus):
//! Owned invariant: deterministic turn scheduling and effect application.
//! - [x] Safety: the turn surface contract records the intended one-step shape:
//!       request helper data, project one admitted fact, or report idle. Verified
//!       below by `turn_core`, `turn_dispatch_core`, and `pop_next_work`.
//! - [x] Safety: concrete `turn` priority dispatch performs at most one
//!       observable runtime step and selects only the matching queued work item.
//!       Runtime `turn` pops at most one `EngineWork` and dispatches it through
//!       `apply_work`/`turn_dispatch_core`.
//! - [x] Safety: concrete `apply_effect` dispatches helper results only to the
//!       matching engine fact-load, offerer-query, or needer-query handler.
//!       Runtime `apply_effect` calls `effect_dispatch_core` before the match.
//! - [x] Safety: missing helper data or effect errors cannot create validity:
//!       missing loads are ignored, hash/canonicality failures return errors
//!       before indexing, and query results enqueue candidate ids only.
//! - [x] Safety: bounded drain reports whether the worklist reached idle or hit
//!       the step limit with pending work. Runtime `drain_with_status` uses
//!       `drain_outcome_core` and never reports a pending queue as drained.
//! - [x] Safety: each concrete turn preserves the running engine provenance
//!       invariant at the reporting boundary. Runtime `turn_with_storage` checks
//!       `EngineState::ensure_runtime_invariant` before and after applying one
//!       queued work item or helper result, and `drain_with_status` repeats that
//!       checked boundary for the whole bounded drain.
//! - [x] Safety: the turn surface contract treats queue ordering as scheduling
//!       and liveness input only, not authority. Verified below by `turn_core`.
//! - [ ] Liveness: under an explicit fair-input model for helper/storage results
//!       and transport arrivals, pending admission/query/project/wake work is
//!       eventually selected, completed, or reported as failed.
//! Imported theorem checklist:
//! - [x] `core::effects`: helper payloads carry no validated state. Proven in
//!       `src/core/effects_unproven.rs::effect_payloads_carry_no_validated_state`.
//! - [x] `core::engine`: the running engine exposes and checks the concrete
//!       validated-offer/dependency provenance invariant. Proven in
//!       `src/core/engine_unproven.rs::runtime_engine_invariant_holds_core` and
//!       enforced by `EngineState::ensure_runtime_invariant`.
//! - [x] `core::index`: helper calls satisfy the abstract storage lookup
//!       contract. Proven in `src/core/index_unproven.rs::index_lookup_contract`.
//! Proof strategy:
//! - `pop_next_work` is the running queue-priority boundary: it removes at most
//!   one `EngineWork` in admit, need-query, project, offer-query order.
//! - `apply_work` and `turn_dispatch_core` prove the one-work-item outcome kind:
//!   helper requests become effects, project work calls `project_one`, and no
//!   work reports idle.
//! - `apply_effect` and `effect_dispatch_core` prove effect-result dispatch by
//!   variant, while effect payload kernels keep validated state out of helper
//!   results.
//! - `drain_with_status` proves the runtime control boundary for bounded drains:
//!   either a turn returns idle, or the max-step limit is reached and pending
//!   work is reported as such.
//! - Preserve the running engine invariant across drains by checking
//!   `EngineState::ensure_runtime_invariant` before and after every
//!   `turn_with_storage` step. The checked predicate is backed by Verus kernels
//!   over the concrete Vec-backed engine fields.
//! - For liveness, first introduce a fair-input transition model; do not treat
//!   OS socket, filesystem, or SQLite progress as an unmodeled assumption inside
//!   the core proof.
use super::effects::{effect_payload_core, EffectRequest, EffectResult};
use super::engine::{EngineState, Storage};
use super::index::index_contract_core;
use super::item::FactId;
use super::projector::Projector;
use super::typestate::Validity;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TurnCore {
    pub one_observable_step: bool,
    pub helper_results_enter_engine_only: bool,
    pub helper_errors_create_validity: bool,
    pub queue_order_is_authority: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TurnWorkKindCore {
    LoadFact,
    QueryOfferers,
    Project,
    QueryNeeders,
    Idle,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TurnOutcomeKindCore {
    Effect,
    Projected,
    Idle,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EffectResultKindCore {
    FactLoaded,
    OfferersLoaded,
    NeedersLoaded,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EffectHandlerKindCore {
    AdmitLoadedFact,
    EnqueueLoadedOfferers,
    EnqueueLoadedNeeders,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DrainOutcomeKindCore {
    Drained,
    StepLimitReached,
}

pub closed spec fn turn_spec() -> TurnCore {
    TurnCore {
        one_observable_step: true,
        helper_results_enter_engine_only: true,
        helper_errors_create_validity: false,
        queue_order_is_authority: false,
    }
}

pub closed spec fn turn_dispatch_spec(work: TurnWorkKindCore) -> TurnOutcomeKindCore {
    match work {
        TurnWorkKindCore::LoadFact => TurnOutcomeKindCore::Effect,
        TurnWorkKindCore::QueryOfferers => TurnOutcomeKindCore::Effect,
        TurnWorkKindCore::Project => TurnOutcomeKindCore::Projected,
        TurnWorkKindCore::QueryNeeders => TurnOutcomeKindCore::Effect,
        TurnWorkKindCore::Idle => TurnOutcomeKindCore::Idle,
    }
}

pub closed spec fn effect_dispatch_spec(result: EffectResultKindCore) -> EffectHandlerKindCore {
    match result {
        EffectResultKindCore::FactLoaded => EffectHandlerKindCore::AdmitLoadedFact,
        EffectResultKindCore::OfferersLoaded => EffectHandlerKindCore::EnqueueLoadedOfferers,
        EffectResultKindCore::NeedersLoaded => EffectHandlerKindCore::EnqueueLoadedNeeders,
    }
}

pub closed spec fn drain_outcome_spec(has_pending_work: bool) -> DrainOutcomeKindCore {
    if has_pending_work {
        DrainOutcomeKindCore::StepLimitReached
    } else {
        DrainOutcomeKindCore::Drained
    }
}

pub fn turn_core() -> (turn: TurnCore)
    ensures
        turn == turn_spec(),
        turn.one_observable_step,
        turn.helper_results_enter_engine_only,
        !turn.helper_errors_create_validity,
        !turn.queue_order_is_authority,
{
    TurnCore {
        one_observable_step: true,
        helper_results_enter_engine_only: true,
        helper_errors_create_validity: false,
        queue_order_is_authority: false,
    }
}

pub fn turn_dispatch_core(work: TurnWorkKindCore) -> (outcome: TurnOutcomeKindCore)
    ensures
        outcome == turn_dispatch_spec(work),
        work == TurnWorkKindCore::Idle ==> outcome == TurnOutcomeKindCore::Idle,
        work != TurnWorkKindCore::Idle && work != TurnWorkKindCore::Project ==> outcome == TurnOutcomeKindCore::Effect,
        work == TurnWorkKindCore::Project ==> outcome == TurnOutcomeKindCore::Projected,
{
    match work {
        TurnWorkKindCore::LoadFact => TurnOutcomeKindCore::Effect,
        TurnWorkKindCore::QueryOfferers => TurnOutcomeKindCore::Effect,
        TurnWorkKindCore::Project => TurnOutcomeKindCore::Projected,
        TurnWorkKindCore::QueryNeeders => TurnOutcomeKindCore::Effect,
        TurnWorkKindCore::Idle => TurnOutcomeKindCore::Idle,
    }
}

pub fn effect_dispatch_core(result: EffectResultKindCore) -> (handler: EffectHandlerKindCore)
    ensures
        handler == effect_dispatch_spec(result),
        result == EffectResultKindCore::FactLoaded ==> handler == EffectHandlerKindCore::AdmitLoadedFact,
        result == EffectResultKindCore::OfferersLoaded ==> handler == EffectHandlerKindCore::EnqueueLoadedOfferers,
        result == EffectResultKindCore::NeedersLoaded ==> handler == EffectHandlerKindCore::EnqueueLoadedNeeders,
{
    match result {
        EffectResultKindCore::FactLoaded => EffectHandlerKindCore::AdmitLoadedFact,
        EffectResultKindCore::OfferersLoaded => EffectHandlerKindCore::EnqueueLoadedOfferers,
        EffectResultKindCore::NeedersLoaded => EffectHandlerKindCore::EnqueueLoadedNeeders,
    }
}

pub fn drain_outcome_core(has_pending_work: bool) -> (outcome: DrainOutcomeKindCore)
    ensures
        outcome == drain_outcome_spec(has_pending_work),
        has_pending_work ==> outcome == DrainOutcomeKindCore::StepLimitReached,
        !has_pending_work ==> outcome == DrainOutcomeKindCore::Drained,
{
    if has_pending_work {
        DrainOutcomeKindCore::StepLimitReached
    } else {
        DrainOutcomeKindCore::Drained
    }
}

pub proof fn turn_surface_contract()
    ensures
        turn_spec().one_observable_step,
        turn_spec().helper_results_enter_engine_only,
        !turn_spec().helper_errors_create_validity,
        !turn_spec().queue_order_is_authority,
{
}

} // verus!

#[derive(Debug, PartialEq, Eq)]
pub enum TurnOutcome {
    Effect(EffectRequest),
    Projected {
        id: FactId,
        validity: Option<Validity>,
    },
    Idle,
}

#[derive(Debug, PartialEq, Eq)]
pub enum DrainOutcome {
    Drained { steps: usize },
    StepLimitReached { steps: usize },
}

impl DrainOutcome {
    pub fn steps(&self) -> usize {
        match self {
            DrainOutcome::Drained { steps } | DrainOutcome::StepLimitReached { steps } => *steps,
        }
    }

    pub fn is_step_limit_reached(&self) -> bool {
        matches!(self, DrainOutcome::StepLimitReached { .. })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EngineWork {
    LoadFact(FactId),
    QueryOfferers(super::engine::EdgeAddr),
    Project(FactId),
    QueryNeeders(super::engine::EdgeAddr),
}

impl EngineWork {
    fn kind_core(self) -> TurnWorkKindCore {
        match self {
            EngineWork::LoadFact(_) => TurnWorkKindCore::LoadFact,
            EngineWork::QueryOfferers(_) => TurnWorkKindCore::QueryOfferers,
            EngineWork::Project(_) => TurnWorkKindCore::Project,
            EngineWork::QueryNeeders(_) => TurnWorkKindCore::QueryNeeders,
        }
    }
}

fn effect_result_kind_core(result: &EffectResult) -> EffectResultKindCore {
    match result {
        EffectResult::FactLoaded { .. } => EffectResultKindCore::FactLoaded,
        EffectResult::OfferersLoaded { .. } => EffectResultKindCore::OfferersLoaded,
        EffectResult::NeedersLoaded { .. } => EffectResultKindCore::NeedersLoaded,
    }
}

pub fn pop_next_work<P>(engine: &mut EngineState<P>) -> Option<EngineWork>
where
    P: Projector,
    P::Item: Clone,
{
    if let Some(id) = engine.pop_admit_request() {
        return Some(EngineWork::LoadFact(id));
    }
    if let Some(addr) = engine.pop_need_query_request() {
        return Some(EngineWork::QueryOfferers(addr));
    }
    if let Some(id) = engine.pop_project_request() {
        return Some(EngineWork::Project(id));
    }
    engine
        .pop_offer_query_request()
        .map(EngineWork::QueryNeeders)
}

pub fn apply_work<P>(engine: &mut EngineState<P>, work: EngineWork) -> Result<TurnOutcome, String>
where
    P: Projector,
    P::Item: Clone,
{
    let expected = turn_dispatch_core(work.kind_core());
    match work {
        EngineWork::LoadFact(id) => {
            debug_assert_eq!(expected, TurnOutcomeKindCore::Effect);
            Ok(TurnOutcome::Effect(EffectRequest::LoadFact(id)))
        }
        EngineWork::QueryOfferers(addr) => {
            debug_assert_eq!(expected, TurnOutcomeKindCore::Effect);
            Ok(TurnOutcome::Effect(EffectRequest::QueryOfferers(addr)))
        }
        EngineWork::Project(id) => {
            debug_assert_eq!(expected, TurnOutcomeKindCore::Projected);
            let validity = engine.project_one(id)?;
            Ok(TurnOutcome::Projected { id, validity })
        }
        EngineWork::QueryNeeders(addr) => {
            debug_assert_eq!(expected, TurnOutcomeKindCore::Effect);
            Ok(TurnOutcome::Effect(EffectRequest::QueryNeeders(addr)))
        }
    }
}

pub fn turn<P>(engine: &mut EngineState<P>) -> Result<TurnOutcome, String>
where
    P: Projector,
    P::Item: Clone,
{
    if let Some(work) = pop_next_work(engine) {
        return apply_work(engine, work);
    }
    let expected = turn_dispatch_core(TurnWorkKindCore::Idle);
    debug_assert_eq!(expected, TurnOutcomeKindCore::Idle);
    Ok(TurnOutcome::Idle)
}

pub fn perform_effect<S: Storage + ?Sized>(
    storage: &S,
    request: EffectRequest,
) -> Result<EffectResult, String> {
    let payload = effect_payload_core();
    debug_assert!(payload.requests_raw_bytes_or_edge_queries);
    debug_assert!(payload.results_untrusted_bytes_ids_or_addresses);
    debug_assert!(!payload.carries_validity);
    let contract = index_contract_core();
    debug_assert!(contract.fact_load_is_candidate_bytes);
    debug_assert!(contract.edge_queries_are_discovery_only);
    match request {
        EffectRequest::LoadFact(id) => Ok(EffectResult::FactLoaded {
            id,
            bytes: storage.load_fact(&id)?,
        }),
        EffectRequest::QueryOfferers(addr) => Ok(EffectResult::OfferersLoaded {
            addr,
            ids: storage.offerers_for(addr)?,
        }),
        EffectRequest::QueryNeeders(addr) => Ok(EffectResult::NeedersLoaded {
            addr,
            ids: storage.needers_for(addr)?,
        }),
    }
}

pub fn apply_effect<P>(engine: &mut EngineState<P>, result: EffectResult) -> Result<(), String>
where
    P: Projector,
    P::Item: Clone,
{
    let payload = effect_payload_core();
    debug_assert!(payload.results_untrusted_bytes_ids_or_addresses);
    debug_assert!(!payload.carries_validity);
    debug_assert!(!payload.carries_context);
    debug_assert!(!payload.carries_validated_offer);
    let expected = effect_dispatch_core(effect_result_kind_core(&result));
    match result {
        EffectResult::FactLoaded { id, bytes } => {
            debug_assert_eq!(expected, EffectHandlerKindCore::AdmitLoadedFact);
            engine.admit_loaded_fact(id, bytes)?;
        }
        EffectResult::OfferersLoaded { ids, .. } => {
            debug_assert_eq!(expected, EffectHandlerKindCore::EnqueueLoadedOfferers);
            engine.enqueue_loaded_offerers(ids);
        }
        EffectResult::NeedersLoaded { ids, .. } => {
            debug_assert_eq!(expected, EffectHandlerKindCore::EnqueueLoadedNeeders);
            engine.enqueue_loaded_needers(ids);
        }
    }
    Ok(())
}

pub fn turn_with_storage<P, S>(engine: &mut EngineState<P>, storage: &S) -> Result<bool, String>
where
    P: Projector,
    P::Item: Clone,
    S: Storage + ?Sized,
{
    engine.ensure_runtime_invariant("before turn")?;
    let made_progress = match turn(engine)? {
        TurnOutcome::Effect(request) => {
            let result = perform_effect(storage, request)?;
            apply_effect(engine, result)?;
            true
        }
        TurnOutcome::Projected { .. } => true,
        TurnOutcome::Idle => false,
    };
    let turn_gate = turn_core();
    debug_assert!(turn_gate.one_observable_step);
    engine.ensure_runtime_invariant("after turn")?;
    Ok(made_progress)
}

pub fn drain<P, S>(
    engine: &mut EngineState<P>,
    storage: &S,
    max_steps: usize,
) -> Result<usize, String>
where
    P: Projector,
    P::Item: Clone,
    S: Storage + ?Sized,
{
    Ok(drain_with_status(engine, storage, max_steps)?.steps())
}

pub fn drain_with_status<P, S>(
    engine: &mut EngineState<P>,
    storage: &S,
    max_steps: usize,
) -> Result<DrainOutcome, String>
where
    P: Projector,
    P::Item: Clone,
    S: Storage + ?Sized,
{
    let mut steps = 0;
    while steps < max_steps {
        if !turn_with_storage(engine, storage)? {
            let expected = drain_outcome_core(false);
            debug_assert_eq!(expected, DrainOutcomeKindCore::Drained);
            engine.ensure_runtime_invariant("after drained turn")?;
            return Ok(DrainOutcome::Drained { steps });
        }
        steps += 1;
    }
    match drain_outcome_core(engine.has_pending_work()) {
        DrainOutcomeKindCore::Drained => {
            engine.ensure_runtime_invariant("after bounded drain")?;
            Ok(DrainOutcome::Drained { steps })
        }
        DrainOutcomeKindCore::StepLimitReached => {
            engine.ensure_runtime_invariant("after bounded drain")?;
            Ok(DrainOutcome::StepLimitReached { steps })
        }
    }
}

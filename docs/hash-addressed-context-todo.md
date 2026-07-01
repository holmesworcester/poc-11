# Hash-Addressed Context TODO

This document tracks the plan to make facts and reusable projection contexts
content-addressed so storage and map lookups are not part of the safety proof.

## Goal

Safety should not rely on `HashMap`, SQLite, or helper lookup correctness. A
lookup may return missing, stale, or wrong bytes, but wrong bytes must be
detected before they can influence validity.

The intended boundary is:

```text
requested id -> untrusted lookup -> bytes -> recompute hash -> decode -> typed value
```

Only the typed value after hash verification and decode may enter core
projection logic.

## Core Safety Rule

- [ ] Facts are addressed by canonical bytes:
      `FactId = H(canonical_fact_bytes)`.
- [ ] Optional reusable contexts are addressed by canonical bytes:
      `ContextId = H(canonical_context_bytes)`.
- [ ] Storage/map lookup results are treated as untrusted bytes.
- [ ] A checked lookup returns a decoded value only if the recomputed hash
      equals the requested id and decode succeeds.
- [ ] Failed checked lookups make no validity-state change.
- [ ] Projectors receive only typed context entries that passed the checked
      lookup boundary or were already present in verified memory.

## What This Simplifies

- [ ] We do not need to prove the internal correctness of `HashMap` for safety.
- [ ] We do not need to prove SQLite returns the value associated with a key for
      safety.
- [ ] We only prove that bad lookup results are rejected before projection.
- [ ] Storage helpers remain performance/liveness dependencies, not validity
      dependencies.

## What This Does Not Replace

- [ ] Core must still prove context provenance: every context entry used for
      projection came from a valid owner fact.
- [ ] Core must still preserve owner fact ids on context entries.
- [ ] Projectors must still prove their fact-family validity rules.
- [ ] Link must still prove parent/root transitivity from valid parent context.
- [ ] Liveness still depends on fair input and storage returning useful data.

## Running-Code Shape

- [ ] Add a small checked-load API in core/helper boundary code:

      ```text
      checked_load_fact(id) -> Option<DecodedFact>
      checked_load_context(id) -> Option<DecodedContext>
      ```

- [ ] Keep hashing and byte IO in helpers, but make the proof-facing core
      consume the checked typed result.
- [ ] Keep the running implementation simple first, preferably Vec-backed or
      otherwise Verus-friendly.
- [ ] Add `HashMap`/SQLite only behind the checked-load boundary.
- [ ] Do not prove over a separate fake model when the running code can be
      simplified instead.

## Proof Obligations

- [ ] Prove checked fact lookup:
      if it returns `Some(fact)`, then `fact.id == H(fact.canonical_bytes)` and
      `decode(fact.canonical_bytes) == fact`.
- [ ] Prove checked context lookup:
      if it returns `Some(context)`, then
      `context.id == H(context.canonical_bytes)` and
      `decode(context.canonical_bytes) == context`.
- [ ] Prove failed checked lookup is inert:
      it does not validate facts, promote offers, or update projected state.
- [ ] Prove projection context construction uses only checked or already
      verified entries.
- [ ] Prove context entries preserve `owner_fact_id`.
- [ ] Prove projector validity depends on typed context values and owner ids,
      not on storage/map behavior.

## Implementation Tasks

- [ ] Define canonical context encoding only if contexts become first-class
      persisted/cacheable values.
- [ ] Prefer hashing individual fact bytes and context entries first if full
      context snapshots are not needed yet.
- [ ] Add tests that corrupt lookup bytes and show checked load rejects them.
- [ ] Add tests that request one id but return another fact's bytes and show the
      mismatch is rejected.
- [ ] Add tests that malformed bytes are rejected before projection.
- [ ] Add Verus proof checklist entries beside the checked-load functions once
      those functions exist.

## Open Design Questions

- [ ] Are full context snapshots actually needed, or are checked fact/context
      entry loads enough for the current engine?
- [ ] Should context ids commit to entry order, or should context encoding sort
      entries canonically?
- [ ] Should persisted context snapshots be purely a cache, with replay able to
      rebuild context from validated offers?
- [ ] Which layer owns canonical context encoding: core, or each fact family
      that defines the context it consumes?


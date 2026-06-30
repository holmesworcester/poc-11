//! Link fact family, kept in poc-10-style family-directory shape.
//!
//! Fact-family contract (do not weaken):
//! - `project` is the only link module that defines link semantics: codec,
//!   extraction, projection, root/domain meaning, and link-specific theorems.
//! - `api` is only an observation/report layer. It may call replay and read the
//!   resulting projector-owned state, but it must not construct, admit, project,
//!   or walk persisted fact bytes directly.
//! - `cli` is the unproven app adapter. It may call project-owned deterministic
//!   constructors and core admission, but it must not define link semantics or
//!   create proof evidence.
//! - This contract is part of the proof plan. Do not weaken or move these
//!   responsibilities without updating the proof plan and the source-contract
//!   tests in `tests/documentation.rs`.
//!
//! Invariant checklist (Verus):
//! Owned invariant: link family module shape.
//! - [x] Safety: all link-specific meaning lives in the `project`
//!       module; adapter modules do not define link semantics.
//! - [x] Safety: app/report modules cannot define link semantics or proof
//!       evidence. Enforced by source-contract tests.
//! - [x] Safety: this module is re-export-only; it adds no behavior to prove.
//!       Enforced by source-contract tests.
//! Imported theorem checklist:
//! - [x] `facts::link::project` owns link-family semantics and Verus-visible
//!       supplied-chain link/core preservation plus derivable-chain transitive
//!       validity. Proven in
//!       `src/facts/link/project.rs::replay_preserves_supplied_link_chain_to_anchor`
//!       and `src/facts/link/project.rs::derivable_link_has_transitive_validity`.
//! - [ ] `facts::link::api_unproven` and `facts::link::cli_unproven` own their
//!       adapter/reporting local invariants. Owners:
//!       `src/facts/link/api_unproven.rs`, and
//!       `src/facts/link/cli_unproven.rs`.
//! Proof strategy:
//! - Prove by source inspection/contract test that this file contains only module
//!   declarations and re-exports.
//! - Prove no functions or data constructors are defined here.
pub mod api_unproven;
pub mod cli_unproven;
pub mod project;

pub use api_unproven::{chain_report, projected_from_engine, Report};
pub use project::{
    fixed_link_content, link_edges, link_from_params, link_id, link_project_validity,
    link_semantic_root, valid_link_key, Link, LinkProjector, LinkState, ProjectedLink, LINK,
    LINK_CONTENT_BYTES, LINK_WIRE_BYTES, TAG_LINK,
};

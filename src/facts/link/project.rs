//! Link codec, extraction, and projection. These belong together because versioned
//! byte interpretation is part of the meaning that extraction/projection prove.
//!
//! A link carries an optional `prev` and an optional root/domain id. Roots encode
//! `prev=None, root=None` and use their own fact id as semantic root. Children
//! encode `prev=Some(parent_id), root=Some(anchor_id)`. `extract` emits an OFFER
//! for `valid_link(self_id, root_id)` and, for a child, a NEED for
//! `valid_link(parent_id, root_id)`. `project` makes a child valid only when that
//! same-root parent statement is in validated context; a root is valid by itself.
//!
//! POLICY. A link is valid iff:
//!   1. CODEC. Its bytes decode canonically to exactly one `Link`, and its id is
//!      derived from those canonical bytes.
//!   2. SHAPE. It is either a root, a child, or malformed.
//!   3. EXTRACT. Roots assert `valid_link(self,self)`; children assert
//!      `valid_link(self,root)` and need `valid_link(parent,root)`; malformed
//!      links assert nothing.
//!   4. CONTEXT. A child may validate only from exact owner-sensitive parent/root
//!      context whose offer owner is the declared `prev` fact.
//!   5. PROJECT. A valid projection promotes only its own statement and emits no
//!      raw facts.
//!   6. STATE. Projection updates only this link id's read-model entry.
//!   7. COMPOSE. The local child step composes with core/replay provenance into
//!      a recursively derivable same-root chain.
//!
//! Fact-family contract (do not weaken):
//! - Scope: the only home for link semantics.
//! - Owned here: `Link`, `LinkState`, `LinkProjector`, link codec, link
//!   deterministic constructors, extraction, projection, root/domain
//!   interpretation, projector-owned read-model state, and link-specific
//!   theorems.
//! - Allowed dependency: core supplies `Admitted`, asserted/validated edge types,
//!   `Context`, and `Validity`; core proves validated-context provenance.
//! - Forbidden here: durable storage access, CLI/report formatting, network IO,
//!   SQLite, and command admission policy.
//! - The root/domain field is interpreted here. App admission may only pass
//!   explicit parameters into `link_from_params`.
//!
//! Invariant checklist (Verus):
//! Owned invariant: link-family semantics and its `Projector` implementation.
//! - [x] Safety: canonical link codec bridge: `LinkProjector::encode` delegates
//!       to an executable Verus byte builder for
//!       `tag | has_prev | prev[32] | has_root | root[32] | content[40]`, the
//!       proof-facing byte sequence preserves fixed prev/root/content fields, and
//!       `LinkProjector::decode` delegates acceptance and prev/root/content
//!       byte segmentation to the executable Verus decoder before converting
//!       32-byte id segments into runtime `FactId`s. Verified below by
//!       `link_encode_bytes_core`, `link_decode_header_core`,
//!       `link_decode_bytes_core`,
//!       `canonical_link_bytes_round_trip`, `codec_flag_core`,
//!       `link_codec_layout_core`, `decode_header_accepts_only_canonical_layout`,
//!       `codec_layout_rejects_bad_tag`,
//!       `codec_layout_rejects_bad_flags`, `codec_layout_rejects_truncation`,
//!       and `codec_layout_rejects_extra_bytes`.
//! - [x] Safety: project-owned construction: command parameters determine only
//!       fixed link content, `prev`, and claimed root/domain; app code cannot
//!       assign ids, edges, or validity. Verified below in this file.
//! - [x] Safety: well-formed parent naming: for any child
//!       `link.prev == Some(parent_id)` and `link.root == Some(root_id)`,
//!       extraction asserts exactly one need for `valid_link(parent_id, root_id)`;
//!       no other field or app input can choose the parent dependency. Verified
//!       below in this file.
//! - [x] Safety: malformed `prev`/`root` combinations assert no edges and project
//!       invalid. Verified below in this file.
//! - [x] Safety: starter validity rule: a root (`prev=None`) is valid; a child is
//!       valid exactly when validated context contains
//!       `valid_link(parent_id, root_id)` owned by the child's declared parent
//!       fact. Verified below in this file.
//! - [x] Safety: same-root/domain preservation: a child is valid only when its
//!       claimed root/domain matches the validated parent statement it depends on,
//!       and the child's promoted self-offer carries that same root/domain.
//!       Verified below in this file.
//! - [x] Safety: Verus-visible statement-to-owner: every validated link offer at
//!       `valid_link_key(link_id, root_id)` was promoted from a valid link fact
//!       whose owner is `link_id` and whose asserted offer address is the same
//!       link/root statement. Verified below by
//!       `validated_link_offer_statement_to_owner_from_engine`, importing the
//!       core engine provenance theorem.
//! - [x] Safety: projection output update ownership: projecting `link_id` returns
//!       only an update owner equal to `link_id`. Verified below in this file.
//! - [x] Safety: update application scope: `apply_update` is insert/ignore by `link_id`
//!       for `LinkState.seen` and `LinkState.projected`. Verified below in this
//!       file.
//! - [x] Safety: projected chain entry shape: each projection may create only the
//!       current fact's `ProjectedLink`. A complete child entry is built only by
//!       appending the current child id to a complete same-root parent entry,
//!       preserves root/depth/length/head shape, and has ids exactly equal to
//!       `parent.ids + [self]`. `ProjectedLink` is read-model state, not validity
//!       evidence. Verified below in this file by `projected_report_core`,
//!       `singleton_projected_ids_core`, `child_projected_ids_core`,
//!       `root_projected_report_is_complete_self`,
//!       `complete_child_report_requires_complete_same_root_parent`,
//!       `singleton_projected_ids_are_exact`, and
//!       `child_projected_ids_are_parent_plus_self`.
//! - [x] Safety: no emitted-fact authority leak: link projection emits no new raw
//!       facts. Verified below in this file.
//! - [x] Safety: Verus-visible chain preservation with core: using `core::engine`
//!       and `core::play` provenance, a supplied valid same-root link chain and
//!       its validated statements remain backed by a replay state satisfying the
//!       engine invariant; no theorem here claims anchor uniqueness or derives
//!       chain existence from engine state alone.
//!       Verified below by `root_link_chain_to_anchor`,
//!       `child_extends_link_chain`, and
//!       `replay_preserves_supplied_link_chain_to_anchor`.
//! - [x] Safety: Verus-visible transitive link validity over recorded core
//!       dependencies: for any supplied same-root link chain whose child-parent
//!       dependencies are recorded by core, every link id in the chain is valid
//!       and each child depends on a validated same-root parent offer. Verified
//!       below by `core_recorded_link_chain_has_only_valid_links`.
//! - [x] Safety: Verus-visible derivable transitive link validity: for any
//!       decoded-link world, if a link recursively derives through its declared
//!       `prev/root` fields and core-recorded dependency edges to a root, then
//!       that derivation's head and every recursively reached ancestor are valid
//!       and every child step is backed by a validated same-root parent offer.
//!       Verified below by `derivable_link_has_transitive_validity`.
//! Imported theorem checklist:
//! - [x] `core::item`: fact ids are content addresses for canonical bytes. Proven
//!       in `src/core/item_unproven.rs::fact_id_content_address`.
//! - [x] `core::offer`: asserted edge constructors and match addresses have fixed
//!       meaning. Proven in
//!       `src/core/offer_unproven.rs::asserted_edge_address_shape`.
//! - [x] `core::typestate`: `Context::has_offer_from` is exact owner-sensitive
//!       validated-offer lookup. Proven in
//!       `src/core/typestate.rs::context_lookup_exact`.
//! - [x] `core::engine` model scope: Verus-visible context/promotion gates
//!       relate context offers to valid owners. Proven in
//!       `src/core/engine_unproven.rs::engine_transition_preserves_validated_context_provenance`
//!       and `src/core/engine_unproven.rs::engine_transition_trace_preserves_invariant`.
//! - [x] `core::engine` model scope: the Verus-visible engine model exposes
//!       statement provenance for a validated offer. Proven in
//!       `src/core/engine_unproven.rs::engine_validated_offer_for_has_valid_owner`.
//! - [x] `core::engine` model scope: the Verus-visible engine model exposes
//!       dependency provenance for recorded consumer/provider edges. Proven in
//!       `src/core/engine_unproven.rs::engine_dependency_edge_has_valid_provider`.
//! - [x] `core::play` model scope: Verus-visible replay traces preserve engine
//!       validity. Proven in
//!       `src/core/play_unproven.rs::replay_reports_engine_validity`.
//! - [x] `core::engine` runtime bridge: concrete `EngineState` checks the
//!       validated-context/dependency invariant over actual Vec-backed runtime
//!       fields before turn/play can report results. Proven in
//!       `src/core/engine_unproven.rs::runtime_engine_invariant_holds_core` and
//!       enforced by `EngineState::ensure_runtime_invariant`.
//! - [x] `core::turn` runtime bridge: concrete bounded drains preserve the
//!       checked engine invariant while driving helper effects through running
//!       engine handlers. Proven in
//!       `src/core/turn_unproven.rs::turn_with_storage`,
//!       `src/core/turn_unproven.rs::apply_effect`, and
//!       `src/core/turn_unproven.rs::drain_with_status`.
//! - [x] `core::play` runtime bridge: top-level concrete replay/wake validity
//!       reports are returned only after bounded drain reaches idle and the
//!       checked runtime engine invariant holds. Proven in the running
//!       `src/core/play_unproven.rs::Replay::drain` path.
//! Local theorem checklist:
//! - [x] Local link same-root extraction/projection kernel. Proven below by
//!       `extract_link_core`, `project_link_core`,
//!       `codec_flag_core`,
//!       `link_codec_layout_core`,
//!       `codec_layout_rejects_bad_tag`,
//!       `codec_layout_rejects_bad_flags`,
//!       `codec_layout_rejects_truncation`,
//!       `codec_layout_rejects_extra_bytes`,
//!       `child_extraction_offer_and_need_same_root`,
//!       `valid_child_requires_declared_parent_context`,
//!       `valid_child_requires_validated_same_root_parent`, and
//!       `valid_child_projection_uses_declared_context_and_emits_self_offer`,
//!       `valid_projection_statement_equals_extracted_offer`.
//! - [x] Local link sequence composition step. Proven below by
//!       `root_link_chain_to_anchor`, `child_extends_link_chain`, and
//!       `replay_preserves_supplied_link_chain_to_anchor`.
//! - [x] Local link output/read-model kernel. Proven below by
//!       `projection_update_owner_is_self`,
//!       `valid_projection_statement_owned_by_projected_link`,
//!       `valid_projection_statement_to_owner_and_root`,
//!       `link_from_params_constructs_only_link_fields`,
//!       `apply_update_is_insert_ignore_by_link_id`,
//!       `projected_report_core`,
//!       `complete_child_report_requires_complete_same_root_parent`, and
//!       `singleton_projected_ids_core`,
//!       `child_projected_ids_core`,
//!       `singleton_projected_ids_are_exact`,
//!       `child_projected_ids_are_parent_plus_self`, and
//!       `link_emitted_fact_count_core`.
//! - [x] Link/core supplied-chain preservation over the Verus-visible replay
//!       model. Proven below by
//!       `replay_preserves_supplied_link_chain_to_anchor`.
//! - [x] Link/core transitive validity over recorded dependencies. Proven below
//!       by `core_recorded_link_chain_has_only_valid_links`.
//! - [x] Link-owned derivable-chain transitive validity over decoded links and
//!       core-recorded dependencies. Proven below by
//!       `derivable_link_has_transitive_validity`.
//! Proof strategy:
//! - Prove the executable canonical byte builder preserves fixed
//!   prev/root/content fields and prove rejection cases for tag/flag/length.
//! - Prove `link_from_params` constructs only fixed `content`, `prev`, and
//!   claimed root/domain, leaving id, edges, and validity to core/projector
//!   paths.
//! - Prove `extract` is exactly `link_edges`: well-formed roots offer
//!   `valid_link(self_id,self_id)`; well-formed children offer
//!   `valid_link(self_id,root_id)` and need `valid_link(prev,root_id)`;
//!   malformed `prev`/`root` combinations emit no edges.
//! - Prove `project` implements `link_project_validity`, returns only current-id
//!   `LinkUpdate` values for `LinkState`, and emits no facts.
//! - Prove `update_owner` returns the update's owner id exactly, and
//!   `apply_update` is insert/ignore by fact id and cannot update any entry
//!   except the update's owner id.
//! - Prove complete projected chain entries are inductive read-model state for
//!   the current fact only: root case records self/root/depth/length/id-count;
//!   child case appends the current child id to the already-projected complete
//!   same-root parent entry, increments counters, and records `self` as the
//!   modeled head. Runtime id-vector construction routes through Verus-visible
//!   `[self]` and `parent + [self]` helpers.
//! - Prove the statement-to-owner lemma from `link_edges`, `valid_link_key`,
//!   content addressing, and the core engine validated-offer provenance theorem.
//! - Prove the same-root parent-chain step over a concrete sequence: root case
//!   `prev=None, root=None` gives `valid_link(self,self)`; child step extends an
//!   existing sequence only when the child names the previous head and preserves
//!   the same root/domain id.
//! - Prove the link/core recorded-dependency theorem by combining the link chain
//!   predicate, the link statement-to-owner theorem, and core's recorded
//!   dependency-provider theorem.
//! - Prove the stronger link-owned derivability theorem by induction on a bounded
//!   parent walk through decoded link facts: root derivations end at
//!   `prev=None, root=None`; child derivations must name a decoded parent,
//!   preserve root/domain id, carry a core-recorded dependency to the parent's
//!   statement, and recursively derive the parent.
//!
//! Reader map:
//! - Vocabulary defines the runtime and Verus-visible nouns.
//! - Spec models define intended meaning.
//! - Executable kernels prove running Verus-visible implementations.
//! - Lemmas expose reusable theorem facts.
//! - Runtime implementation routes real Rust behavior through the kernels.
//! - Wiring and boundary code connects link semantics to the generic projector.
use std::collections::BTreeMap;

use crate::core::admit::Admitted;
use crate::core::item::{fact_id, FactId};
use crate::core::offer::{Key, Offer, Role};
use crate::core::projector::{ProjectOutcome, Projector};
use crate::core::typestate::{Asserted, Context, Validity};
use vstd::prelude::*;

// === Vocabulary ===
//
// Role: establish the runtime and Verus-visible nouns before making claims.
// Invariants covered: none directly; this is the language every later
// invariant uses.
// Phase: naming. Readers see what a link, projected entry, statement, and
// root/child/malformed shape mean before reading models or proofs.
// Correctness narrative: later claims are only understandable because every
// runtime object has a small Verus-visible counterpart.

// Runtime Surface.
//
// Defines the user-visible Rust objects: `Link`, `ProjectedLink`, `LinkState`,
// `LinkUpdate`, and `LinkProjector`. This is the public behavior the proof must
// stay attached to.

/// Wire tag distinguishing a link fact from other frames on the network.
pub const TAG_LINK: u8 = 0x01;
/// Fixed payload width: little-endian timestamp plus a 32-byte label digest.
pub const LINK_CONTENT_BYTES: usize = 40;
/// Fixed link fact wire width:
/// tag | has_prev | prev[32] | has_root | root[32] | content[40].
pub const LINK_WIRE_BYTES: usize = 107;
/// The single match namespace.
pub const LINK: Role = Role(1);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Link {
    pub content: [u8; LINK_CONTENT_BYTES],
    pub prev: Option<FactId>,
    pub root: Option<FactId>,
}

/// The projector's private read-model: id -> projected chain entry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProjectedLink {
    pub complete: bool,
    pub root: FactId,
    pub depth: u64,
    pub length: u64,
    /// root..head order for complete projected entries; singleton self for
    /// incomplete entries.
    pub ids: Vec<FactId>,
}

#[derive(Default)]
pub struct LinkState {
    pub seen: BTreeMap<FactId, Validity>,
    pub projected: BTreeMap<FactId, ProjectedLink>,
}

pub struct LinkUpdate {
    pub id: FactId,
    pub link: Link,
    pub validity: Validity,
}

pub struct LinkProjector;

// Proof Vocabulary.
//
// Defines compact Verus-facing ids, statements, validity, projection outputs,
// and report inputs. These are not alternate semantics; they are the proof
// vocabulary used by executable kernels called from runtime/tests.

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IdCore {
    pub w0: u64,
    pub w1: u64,
    pub w2: u64,
    pub w3: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MaybeIdCore {
    None,
    Some(IdCore),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkShapeCore {
    Root,
    Child(IdCore, IdCore),
    Malformed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkCore {
    pub self_id: IdCore,
    pub prev: MaybeIdCore,
    pub root: MaybeIdCore,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ValidityCore {
    Valid,
    Invalid,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkStatementCore {
    pub link_id: IdCore,
    pub root_id: IdCore,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MaybeStatementCore {
    None,
    Some(LinkStatementCore),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkProjectionCore {
    pub validity: ValidityCore,
    pub update_owner: IdCore,
    pub statement: MaybeStatementCore,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkExtractionCore {
    pub offer: MaybeStatementCore,
    pub need: MaybeStatementCore,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProjectedReportCore {
    pub complete: bool,
    pub root: IdCore,
    pub depth: u64,
    pub length: u64,
    pub ids_len: u64,
    pub head: IdCore,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ParentReportCore {
    pub present: bool,
    pub complete: bool,
    pub root: IdCore,
    pub depth: u64,
    pub length: u64,
    pub ids_len: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkConstructionCore {
    pub prev: MaybeIdCore,
    pub root: MaybeIdCore,
    pub assigns_id: bool,
    pub assigns_edges: bool,
    pub assigns_validity: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkUpdateApplyCore {
    pub seen_key: IdCore,
    pub projected_key: IdCore,
    pub insert_seen: bool,
    pub insert_projected: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LinkCodecLayoutCore {
    pub tag: u8,
    pub prev_flag: u8,
    pub root_flag: u8,
    pub input_len: u64,
    pub accepted: bool,
    pub content_offset: u64,
}

#[derive(Debug, PartialEq, Eq)]
pub struct LinkDecodedBytesCore {
    pub layout: LinkCodecLayoutCore,
    pub prev_present: bool,
    pub prev_bytes: Vec<u8>,
    pub root_present: bool,
    pub root_bytes: Vec<u8>,
    pub content: Vec<u8>,
}

// Shape Predicates And Statement Helpers.
//
// Defines the root/child/malformed split and canonical statement constructors.
// Covers the SHAPE policy vocabulary and prevents every later phase from
// reinterpreting `prev` and `root` independently.

pub closed spec fn id_eq_spec(left: IdCore, right: IdCore) -> bool {
    left.w0 == right.w0 && left.w1 == right.w1 && left.w2 == right.w2 && left.w3 == right.w3
}

pub fn id_eq(left: IdCore, right: IdCore) -> (equal: bool)
    ensures
        equal == id_eq_spec(left, right),
{
    left.w0 == right.w0 && left.w1 == right.w1 && left.w2 == right.w2 && left.w3 == right.w3
}

pub closed spec fn link_shape_spec(link: LinkCore) -> LinkShapeCore {
    match (link.prev, link.root) {
        (MaybeIdCore::None, MaybeIdCore::None) => LinkShapeCore::Root,
        (MaybeIdCore::Some(parent), MaybeIdCore::Some(root)) => LinkShapeCore::Child(parent, root),
        _ => LinkShapeCore::Malformed,
    }
}

pub fn link_shape_core(link: LinkCore) -> (shape: LinkShapeCore)
    ensures
        shape == link_shape_spec(link),
{
    match (link.prev, link.root) {
        (MaybeIdCore::None, MaybeIdCore::None) => LinkShapeCore::Root,
        (MaybeIdCore::Some(parent), MaybeIdCore::Some(root)) => LinkShapeCore::Child(parent, root),
        _ => LinkShapeCore::Malformed,
    }
}

pub closed spec fn is_root(link: LinkCore) -> bool {
    match (link.prev, link.root) {
        (MaybeIdCore::None, MaybeIdCore::None) => true,
        _ => false,
    }
}

pub closed spec fn is_child(link: LinkCore) -> bool {
    match (link.prev, link.root) {
        (MaybeIdCore::Some(_), MaybeIdCore::Some(_)) => true,
        _ => false,
    }
}

pub closed spec fn is_malformed(link: LinkCore) -> bool {
    !is_root(link) && !is_child(link)
}

#[allow(clippy::match_like_matches_macro)]
pub fn is_root_core(link: LinkCore) -> (root: bool)
    ensures
        root == is_root(link),
{
    match (link.prev, link.root) {
        (MaybeIdCore::None, MaybeIdCore::None) => true,
        _ => false,
    }
}

#[allow(clippy::match_like_matches_macro)]
pub fn is_child_core(link: LinkCore) -> (child: bool)
    ensures
        child == is_child(link),
{
    match (link.prev, link.root) {
        (MaybeIdCore::Some(_), MaybeIdCore::Some(_)) => true,
        _ => false,
    }
}

pub closed spec fn link_statement_spec(link_id: IdCore, root_id: IdCore) -> MaybeStatementCore {
    MaybeStatementCore::Some(LinkStatementCore { link_id, root_id })
}

pub closed spec fn no_link_statement_spec() -> MaybeStatementCore {
    MaybeStatementCore::None
}

pub fn link_statement_core(link_id: IdCore, root_id: IdCore) -> (statement: MaybeStatementCore)
    ensures
        statement == link_statement_spec(link_id, root_id),
{
    MaybeStatementCore::Some(LinkStatementCore { link_id, root_id })
}

pub closed spec fn statement_is_self_root(statement: MaybeStatementCore, self_id: IdCore) -> bool {
    statement == link_statement_spec(self_id, self_id)
}

pub closed spec fn statement_is_self_claimed_root(
    statement: MaybeStatementCore,
    self_id: IdCore,
    claimed_root: IdCore,
) -> bool {
    statement == link_statement_spec(self_id, claimed_root)
}

pub closed spec fn zero_id_core() -> IdCore {
    IdCore {
        w0: 0,
        w1: 0,
        w2: 0,
        w3: 0,
    }
}

pub closed spec fn chain_head_id(chain: Seq<LinkCore>) -> IdCore {
    if chain.len() == 0 {
        zero_id_core()
    } else {
        chain[chain.len() - 1].self_id
    }
}

pub closed spec fn engine_id_for_link_id(id: IdCore) -> crate::core::engine::EngineIdCore {
    crate::core::engine::EngineIdCore {
        w0: id.w0,
        w1: id.w1,
        w2: id.w2,
        w3: id.w3,
    }
}

pub closed spec fn link_statement_addr_core(
    link_id: IdCore,
    root_id: IdCore,
) -> crate::core::engine::EngineAddrCore {
    crate::core::engine::EngineAddrCore {
        role: 1,
        scope: 0,
        key_subject: engine_id_for_link_id(link_id),
        key_domain: engine_id_for_link_id(root_id),
    }
}

// === Spec Models ===
//
// Role: define intended meaning in pure proof terms.
// Invariants covered: codec shape, extraction, validity, update scope, report
// shape, and composition policy.
// Phase: specification. Each model says what a correct executable kernel must
// implement.
// Correctness narrative: the models are the contract; later kernels and
// runtime calls show that real code follows it.

// Projection Validity Model.
//
// This is the central validity rule for the link family. It says which
// statement a link is allowed to promote, and under what authority.
//
// A root link is self-authorizing: it promotes `valid_link(self, self)`. A
// child link is not self-authorizing: it may promote `valid_link(self, root)`
// only when validated context already contains `valid_link(parent, root)` owned
// by the declared parent fact. Malformed links promote nothing.
//
// This section covers the CONTEXT, PROJECT, malformed-shape, and same-root
// preservation invariants. It is a model section, so it does not prove runtime
// behavior by itself; it names the rule that the executable projection kernel
// and runtime projector must implement.

pub closed spec fn projection_spec(
    link: LinkCore,
    declared_parent_context: bool,
) -> LinkProjectionCore {
    match link_shape_spec(link) {
        LinkShapeCore::Root => LinkProjectionCore {
            validity: ValidityCore::Valid,
            update_owner: link.self_id,
            statement: link_statement_spec(link.self_id, link.self_id),
        },
        LinkShapeCore::Child(_parent, root) => {
            if declared_parent_context {
                LinkProjectionCore {
                    validity: ValidityCore::Valid,
                    update_owner: link.self_id,
                    statement: link_statement_spec(link.self_id, root),
                }
            } else {
                LinkProjectionCore {
                    validity: ValidityCore::Invalid,
                    update_owner: link.self_id,
                    statement: no_link_statement_spec(),
                }
            }
        }
        LinkShapeCore::Malformed => LinkProjectionCore {
            validity: ValidityCore::Invalid,
            update_owner: link.self_id,
            statement: no_link_statement_spec(),
        },
    }
}

// Extraction Model.
//
// Extraction is the fact's declaration of what it may later claim and what it
// must first obtain from context. This is deliberately context-free:
// extraction does not decide validity, it only exposes the offer/need shape.
//
// Roots offer `valid_link(self, self)`. Children offer `valid_link(self, root)`
// and need `valid_link(parent, root)`. Malformed `prev`/`root` combinations
// expose no edges, so they cannot acquire authority through the engine.
//
// This section covers the EXTRACT invariant and the well-formed parent naming
// invariant. It is the reason projection can later prove that any promoted
// statement equals an extracted offer.

pub closed spec fn extraction_spec(link: LinkCore) -> LinkExtractionCore {
    match link_shape_spec(link) {
        LinkShapeCore::Root => LinkExtractionCore {
            offer: link_statement_spec(link.self_id, link.self_id),
            need: no_link_statement_spec(),
        },
        LinkShapeCore::Child(parent, root) => LinkExtractionCore {
            offer: link_statement_spec(link.self_id, root),
            need: link_statement_spec(parent, root),
        },
        LinkShapeCore::Malformed => LinkExtractionCore {
            offer: no_link_statement_spec(),
            need: no_link_statement_spec(),
        },
    }
}

// Report Fallback Model.
//
// Defines deterministic read-model fallback for incomplete observations.
// Covers the distinction that incomplete reports are display/read-model state,
// not validity evidence.

pub closed spec fn fallback_root_spec(link: LinkCore) -> IdCore {
    match (link.root, link.prev) {
        (MaybeIdCore::Some(root), _) => root,
        _ => link.self_id,
    }
}

// Construction Proof Model.
//
// Defines what command construction may copy: content, `prev`, and `root`
// only. Covers project-owned construction: app code cannot assign ids, edges,
// or validity.

pub closed spec fn link_from_params_spec(prev: MaybeIdCore, root: MaybeIdCore) -> LinkConstructionCore {
    LinkConstructionCore {
        prev,
        root,
        assigns_id: false,
        assigns_edges: false,
        assigns_validity: false,
    }
}

// Update Application Model.
//
// Defines owner-scoped insert/ignore update behavior. Covers update ownership
// and why projection of one fact cannot overwrite another fact's projected
// state.

pub closed spec fn link_update_apply_spec(
    owner: IdCore,
    seen_present: bool,
    projected_present: bool,
) -> LinkUpdateApplyCore {
    LinkUpdateApplyCore {
        seen_key: owner,
        projected_key: owner,
        insert_seen: !seen_present,
        insert_projected: !projected_present,
    }
}

// Canonical Codec Model.
//
// The codec model fixes the byte-level identity of a link. Since fact ids are
// content addresses, validity must be tied to exactly the bytes the runtime
// accepts and emits.
//
// The accepted layout is `tag | has_prev | prev[32] | has_root | root[32] |
// content[40]`. The model names flag meaning, fixed id slots, fixed content
// width, accepted layouts, decoded headers, and rejection cases.
//
// This section covers the CODEC invariant. Without it, the proof could show
// facts about a logical `Link` while runtime accepted a different byte shape.
// The later codec kernels prove that encode/decode follow this model.

pub closed spec fn codec_flag_spec(id: MaybeIdCore) -> u8 {
    match id {
        MaybeIdCore::None => 0,
        MaybeIdCore::Some(_) => 1,
    }
}

pub closed spec fn id_bytes_width() -> u64 {
    32
}

pub closed spec fn tag_link_core() -> u8 {
    1
}

pub closed spec fn flag_bytes(flag: u8) -> u64 {
    if flag == 1 {
        32u64
    } else {
        0u64
    }
}

pub closed spec fn valid_codec_flag(flag: u8) -> bool {
    flag == 0 || flag == 1
}

pub closed spec fn missing_codec_flag() -> u8 {
    255
}

pub closed spec fn link_content_width() -> u64 {
    40
}

pub closed spec fn link_content_offset() -> u64 {
    67
}

pub closed spec fn link_wire_width() -> u64 {
    107
}

pub closed spec fn zero_bytes(bytes: Seq<u8>) -> bool {
    forall |i: int| 0 <= i < bytes.len() ==> bytes[i] == 0
}

pub closed spec fn valid_fixed_id_slot(present: bool, bytes: Seq<u8>) -> bool {
    bytes.len() == 32 && (present || zero_bytes(bytes))
}

pub closed spec fn valid_fixed_content(content: Seq<u8>) -> bool {
    content.len() == link_content_width()
}

pub closed spec fn codec_flag_from_present(present: bool) -> u8 {
    if present {
        1
    } else {
        0
    }
}

pub closed spec fn link_encoded_bytes_spec(
    prev_present: bool,
    prev_bytes: Seq<u8>,
    root_present: bool,
    root_bytes: Seq<u8>,
    content: Seq<u8>,
) -> Seq<u8> {
    seq![tag_link_core()]
        .add(seq![codec_flag_from_present(prev_present)])
        .add(prev_bytes)
        .add(seq![codec_flag_from_present(root_present)])
        .add(root_bytes)
        .add(content)
}

pub closed spec fn link_encoded_content_offset_spec() -> int {
    link_content_offset() as int
}

pub closed spec fn canonical_link_bytes_spec(
    bytes: Seq<u8>,
    prev_present: bool,
    prev_bytes: Seq<u8>,
    root_present: bool,
    root_bytes: Seq<u8>,
    content: Seq<u8>,
) -> bool {
    valid_fixed_id_slot(prev_present, prev_bytes)
        && valid_fixed_id_slot(root_present, root_bytes)
        && valid_fixed_content(content)
        && bytes == link_encoded_bytes_spec(
            prev_present,
            prev_bytes,
            root_present,
            root_bytes,
            content,
        )
}

pub closed spec fn link_codec_layout_spec(
    tag: u8,
    prev_flag: u8,
    root_flag: u8,
    input_len: u64,
) -> LinkCodecLayoutCore {
    LinkCodecLayoutCore {
        tag,
        prev_flag,
        root_flag,
        input_len,
        accepted: tag == tag_link_core()
            && valid_codec_flag(prev_flag)
            && valid_codec_flag(root_flag)
            && input_len == link_wire_width(),
        content_offset: link_content_offset(),
    }
}

pub closed spec fn link_decode_header_spec(bytes: Seq<u8>) -> LinkCodecLayoutCore {
    let input_len = bytes.len() as u64;
    if bytes.len() <= 34 {
        LinkCodecLayoutCore {
            tag: if bytes.len() > 0 { bytes[0] } else { 0 },
            prev_flag: if bytes.len() > 1 { bytes[1] } else { missing_codec_flag() },
            root_flag: missing_codec_flag(),
            input_len,
            accepted: false,
            content_offset: 0,
        }
    } else {
        link_codec_layout_spec(bytes[0], bytes[1], bytes[34], input_len)
    }
}

pub closed spec fn singleton_projected_ids_spec(self_id: IdCore) -> Seq<IdCore> {
    seq![self_id]
}

pub closed spec fn child_projected_ids_spec(parent_ids: Seq<IdCore>, self_id: IdCore) -> Seq<IdCore> {
    parent_ids.push(self_id)
}

pub closed spec fn absent_parent_report_spec(root: IdCore) -> ParentReportCore {
    ParentReportCore {
        present: false,
        complete: false,
        root,
        depth: 0,
        length: 0,
        ids_len: 0,
    }
}

pub closed spec fn root_report_is_complete_self(report: ProjectedReportCore, link: LinkCore) -> bool {
    report.complete
        && report.root == link.self_id
        && report.depth == 0
        && report.length == 1
        && report.ids_len == 1
        && report.head == link.self_id
}

pub closed spec fn complete_child_report_extends_parent(
    report: ProjectedReportCore,
    parent: ParentReportCore,
    link: LinkCore,
) -> bool {
    parent.present
        && parent.complete
        && parent.depth < u64::MAX
        && parent.length < u64::MAX
        && parent.ids_len < u64::MAX
        && report.depth == parent.depth + 1u64
        && report.length == parent.length + 1u64
        && report.ids_len == parent.ids_len + 1u64
        && report.head == link.self_id
        && match link.root {
            MaybeIdCore::Some(root) => id_eq_spec(parent.root, root),
            MaybeIdCore::None => false,
        }
}

// Composition Model.
//
// Local projection proves one link step at a time. Composition explains how
// those local steps fit into a supplied same-root chain and, when the core
// dependency graph is available, how that chain is backed by recorded
// consumer/provider edges.
//
// The chain model is intentionally concrete: the first element is a root
// anchor, each child names the previous head as `prev`, and each child
// preserves the same root/domain id. Core engine and replay proofs are imported
// for validated statement provenance, dependency provenance, and replay
// preservation.
//
// This section covers the COMPOSE invariant while avoiding overclaiming. It
// does not prove anchor uniqueness or discover links from durable storage. It
// offers two proof-facing shapes: a supplied sequence for explicit chain
// arguments, and a decoded-world/fuel model for recursively following `prev`
// pointers through recorded dependencies.

pub closed spec fn link_chain_to_anchor(chain: Seq<LinkCore>, root: IdCore) -> bool
    decreases chain.len(),
{
    if chain.len() == 0 {
        false
    } else if chain.len() == 1 {
        is_root(chain[0])
            && chain[0].self_id == root
            && projection_spec(chain[0], false).validity == ValidityCore::Valid
    } else {
        let parent_chain = chain.subrange(0, chain.len() - 1);
        let child = chain[chain.len() - 1];
        link_chain_to_anchor(parent_chain, root)
            && is_child(child)
            && child.prev == MaybeIdCore::Some(chain_head_id(parent_chain))
            && child.root == MaybeIdCore::Some(root)
            && projection_spec(child, true).validity == ValidityCore::Valid
    }
}

pub closed spec fn chain_contains_validated_link_statements(
    state: crate::core::engine::EngineStateCore,
    chain: Seq<LinkCore>,
    root: IdCore,
) -> bool {
    forall |i: int|
        0 <= i < chain.len() ==>
            crate::core::engine::validated_offer_for(
                state.validated,
                engine_id_for_link_id(#[trigger] chain[i].self_id),
                link_statement_addr_core(chain[i].self_id, root),
            )
}

pub closed spec fn chain_dependencies_recorded_in_core(
    state: crate::core::engine::EngineStateCore,
    chain: Seq<LinkCore>,
    root: IdCore,
) -> bool {
    forall |i: int|
        1 <= i < chain.len() ==>
            crate::core::engine::dependency_edge_for(
                state.dependencies,
                engine_id_for_link_id(#[trigger] chain[i].self_id),
                engine_id_for_link_id(chain[i - 1].self_id),
                link_statement_addr_core(chain[i - 1].self_id, root),
            )
}

pub closed spec fn decoded_world_contains_link(
    world: Seq<LinkCore>,
    id: IdCore,
    link: LinkCore,
) -> bool {
    exists |i: int| 0 <= i < world.len() && world[i].self_id == id && world[i] == link
}

pub closed spec fn link_derivable_from_recorded_dependencies(
    state: crate::core::engine::EngineStateCore,
    world: Seq<LinkCore>,
    link: LinkCore,
    root: IdCore,
    fuel: nat,
) -> bool
    decreases fuel,
{
    if fuel == 0 {
        false
    } else {
        decoded_world_contains_link(world, link.self_id, link)
            && match (link.prev, link.root) {
                (MaybeIdCore::None, MaybeIdCore::None) => {
                    link.self_id == root
                        && projection_spec(link, false).validity == ValidityCore::Valid
                        && crate::core::engine::validated_offer_for(
                            state.validated,
                            engine_id_for_link_id(link.self_id),
                            link_statement_addr_core(link.self_id, root),
                        )
                }
                (MaybeIdCore::Some(parent_id), MaybeIdCore::Some(claimed_root)) => {
                    claimed_root == root
                        && projection_spec(link, true).validity == ValidityCore::Valid
                        && crate::core::engine::validated_offer_for(
                            state.validated,
                            engine_id_for_link_id(link.self_id),
                            link_statement_addr_core(link.self_id, root),
                        )
                        && exists |parent: LinkCore|
                            decoded_world_contains_link(world, parent_id, parent)
                                && crate::core::engine::dependency_edge_for(
                                    state.dependencies,
                                    engine_id_for_link_id(link.self_id),
                                    engine_id_for_link_id(parent_id),
                                    link_statement_addr_core(parent_id, root),
                                )
                                && link_derivable_from_recorded_dependencies(
                                    state,
                                    world,
                                    parent,
                                    root,
                                    (fuel - 1) as nat,
                                )
                }
                _ => false,
            }
    }
}

pub closed spec fn link_transitive_validity_closure(
    state: crate::core::engine::EngineStateCore,
    world: Seq<LinkCore>,
    link: LinkCore,
    root: IdCore,
    fuel: nat,
) -> bool
    decreases fuel,
{
    if fuel == 0 {
        false
    } else {
        link_derivable_from_recorded_dependencies(state, world, link, root, fuel)
            && crate::core::engine::contains_id(
                state.valid,
                engine_id_for_link_id(link.self_id),
            )
            && crate::core::engine::validated_offer_for(
                state.validated,
                engine_id_for_link_id(link.self_id),
                link_statement_addr_core(link.self_id, root),
            )
            && match (link.prev, link.root) {
                (MaybeIdCore::None, MaybeIdCore::None) => link.self_id == root,
                (MaybeIdCore::Some(parent_id), MaybeIdCore::Some(_)) => {
                    exists |parent: LinkCore|
                        decoded_world_contains_link(world, parent_id, parent)
                            && crate::core::engine::dependency_edge_for(
                                state.dependencies,
                                engine_id_for_link_id(link.self_id),
                                engine_id_for_link_id(parent_id),
                                link_statement_addr_core(parent_id, root),
                            )
                            && crate::core::engine::contains_id(
                                state.valid,
                                engine_id_for_link_id(parent_id),
                            )
                            && crate::core::engine::validated_offer_for(
                                state.validated,
                                engine_id_for_link_id(parent_id),
                                link_statement_addr_core(parent_id, root),
                            )
                            && link_transitive_validity_closure(
                                state,
                                world,
                                parent,
                                root,
                                (fuel - 1) as nat,
                            )
                }
                _ => false,
            }
    }
}

// Projected Report Model.
//
// Projected reports are read-model state, not validity evidence. This model
// keeps that distinction explicit.
//
// A valid root produces a complete singleton report. A valid child produces a
// complete report only when the parent report is present, complete, same-root,
// and has counters that can be incremented. Otherwise the child still gets a
// deterministic incomplete observation for the current fact only.
//
// This section covers projected chain entry shape: root, depth, length, head,
// and id path. It explains why reports can be useful to users without becoming
// a second source of authority.

pub closed spec fn projected_report_spec(
    link: LinkCore,
    validity: ValidityCore,
    parent: ParentReportCore,
) -> ProjectedReportCore {
    match (link.prev, link.root, validity) {
        (MaybeIdCore::None, MaybeIdCore::None, ValidityCore::Valid) => ProjectedReportCore {
            complete: true,
            root: link.self_id,
            depth: 0,
            length: 1,
            ids_len: 1,
            head: link.self_id,
        },
        (MaybeIdCore::Some(_parent), MaybeIdCore::Some(root), ValidityCore::Valid) => {
            if parent.present
                && parent.complete
                && id_eq_spec(parent.root, root)
                && parent.depth < u64::MAX
                && parent.length < u64::MAX
                && parent.ids_len < u64::MAX
            {
                ProjectedReportCore {
                    complete: true,
                    root,
                    depth: (parent.depth + 1) as u64,
                    length: (parent.length + 1) as u64,
                    ids_len: (parent.ids_len + 1) as u64,
                    head: link.self_id,
                }
            } else {
                ProjectedReportCore {
                    complete: false,
                    root,
                    depth: 0,
                    length: 1,
                    ids_len: 1,
                    head: link.self_id,
                }
            }
        }
        _ => ProjectedReportCore {
            complete: false,
            root: fallback_root_spec(link),
            depth: 0,
            length: 1,
            ids_len: 1,
            head: link.self_id,
        },
    }
}

// === Executable Kernels ===
//
// Role: implement the spec models as verified executable functions.
// Invariants covered: the same invariant slices as the model layer, now tied
// to running Verus-visible code.
// Phase: implementation proof. These are the bridge from abstract meaning to
// code that runtime/tests actually call.
// Correctness narrative: runtime correctness does not rest on specs alone;
// runtime routes through these kernels.

// Report Helper Kernel.
//
// Implements fallback-root selection used by incomplete projected reports.

pub fn fallback_root_core(link: LinkCore) -> (root: IdCore)
    ensures
        root == fallback_root_spec(link),
{
    match (link.root, link.prev) {
        (MaybeIdCore::Some(root), _) => root,
        _ => link.self_id,
    }
}

// Construction Kernel.
//
// Proves construction copies only caller-supplied link fields and assigns no
// authority-bearing facts.

pub fn link_from_params_core(prev: MaybeIdCore, root: MaybeIdCore) -> (construction: LinkConstructionCore)
    ensures
        construction == link_from_params_spec(prev, root),
        construction.prev == prev,
        construction.root == root,
        !construction.assigns_id,
        !construction.assigns_edges,
        !construction.assigns_validity,
{
    LinkConstructionCore {
        prev,
        root,
        assigns_id: false,
        assigns_edges: false,
        assigns_validity: false,
    }
}

// Extraction Kernel.
//
// Proves executable extraction matches the extraction model for root, child,
// and malformed shapes.

pub fn extract_link_core(link: LinkCore) -> (extraction: LinkExtractionCore)
    ensures
        extraction == extraction_spec(link),
        is_root(link) ==> (
            statement_is_self_root(extraction.offer, link.self_id)
                && extraction.need == MaybeStatementCore::None
        ),
        is_malformed(link) ==> (
            extraction.offer == MaybeStatementCore::None
                && extraction.need == MaybeStatementCore::None
        ),
{
    match link_shape_core(link) {
        LinkShapeCore::Root => LinkExtractionCore {
            offer: link_statement_core(link.self_id, link.self_id),
            need: MaybeStatementCore::None,
        },
        LinkShapeCore::Child(parent, root) => LinkExtractionCore {
            offer: link_statement_core(link.self_id, root),
            need: link_statement_core(parent, root),
        },
        LinkShapeCore::Malformed => LinkExtractionCore {
            offer: MaybeStatementCore::None,
            need: MaybeStatementCore::None,
        },
    }
}

// Update Application Kernel.
//
// Proves update application decisions are owner-keyed insert/ignore decisions.

pub fn link_update_apply_core(
    owner: IdCore,
    seen_present: bool,
    projected_present: bool,
) -> (decision: LinkUpdateApplyCore)
    ensures
        decision == link_update_apply_spec(owner, seen_present, projected_present),
        decision.seen_key == owner,
        decision.projected_key == owner,
        decision.insert_seen == !seen_present,
        decision.insert_projected == !projected_present,
{
    LinkUpdateApplyCore {
        seen_key: owner,
        projected_key: owner,
        insert_seen: !seen_present,
        insert_projected: !projected_present,
    }
}

// Codec Kernels.
//
// These executable helpers implement the canonical byte model. Runtime encode
// and decode route through them, so codec correctness is attached to running
// behavior rather than a spec-only mirror.
//
// The kernels prove flag meaning, accepted layout, header decoding, id/content
// segmentation, byte appending, and canonical byte construction. Rejection
// lemmas sit nearby because malformed byte handling is part of the same story.
//
// This section is what binds runtime `FactId` computation to Verus-visible
// `Link` semantics.

pub fn codec_flag_core(id: MaybeIdCore) -> (flag: u8)
    ensures
        flag == codec_flag_spec(id),
        id == MaybeIdCore::None ==> flag == 0,
        id != MaybeIdCore::None ==> flag == 1,
{
    match id {
        MaybeIdCore::None => 0,
        MaybeIdCore::Some(_) => 1,
    }
}

pub fn link_codec_layout_core(
    tag: u8,
    prev_flag: u8,
    root_flag: u8,
    input_len: u64,
) -> (layout: LinkCodecLayoutCore)
    ensures
        layout == link_codec_layout_spec(tag, prev_flag, root_flag, input_len),
        layout.accepted ==> tag == tag_link_core(),
        layout.accepted ==> valid_codec_flag(prev_flag),
        layout.accepted ==> valid_codec_flag(root_flag),
        layout.accepted ==> input_len == link_wire_width(),
        layout.accepted ==> layout.content_offset == link_content_offset(),
        tag != tag_link_core() ==> !layout.accepted,
        !valid_codec_flag(prev_flag) ==> !layout.accepted,
        !valid_codec_flag(root_flag) ==> !layout.accepted,
{
    LinkCodecLayoutCore {
        tag,
        prev_flag,
        root_flag,
        input_len,
        accepted: tag == 1
            && (prev_flag == 0 || prev_flag == 1)
            && (root_flag == 0 || root_flag == 1)
            && input_len == 107,
        content_offset: 67,
    }
}

pub fn link_decode_header_core(bytes: Vec<u8>) -> (layout: LinkCodecLayoutCore)
    ensures
        layout == link_decode_header_spec(bytes@),
        layout.accepted ==> layout.tag == tag_link_core(),
        layout.accepted ==> valid_codec_flag(layout.prev_flag),
        layout.accepted ==> valid_codec_flag(layout.root_flag),
        layout.accepted ==> layout.input_len == link_wire_width(),
        layout.accepted ==> layout.content_offset == link_content_offset(),
{
    let input_len = bytes.len() as u64;
    if bytes.len() <= 34 {
        LinkCodecLayoutCore {
            tag: if !bytes.is_empty() { bytes[0] } else { 0 },
            prev_flag: if bytes.len() > 1 { bytes[1] } else { 255 },
            root_flag: 255,
            input_len,
            accepted: false,
            content_offset: 0,
        }
    } else {
        link_codec_layout_core(bytes[0], bytes[1], bytes[34], input_len)
    }
}

#[allow(clippy::ptr_arg)]
pub fn copy_range_core(bytes: &Vec<u8>, start: usize, end: usize) -> (out: Vec<u8>)
    requires
        start <= end,
        end <= bytes.len(),
    ensures
        out@ == bytes@.subrange(start as int, end as int),
{
    let mut out = Vec::new();
    let mut i = start;
    while i < end
        invariant
            start <= i <= end,
            end <= bytes.len(),
            out@ == bytes@.subrange(start as int, i as int),
        decreases end - i
    {
        out.push(bytes[i]);
        i += 1;
    }
    out
}

pub fn link_decode_bytes_core(bytes: Vec<u8>) -> (decoded: LinkDecodedBytesCore)
    ensures
        decoded.layout == link_decode_header_spec(bytes@),
        decoded.layout.accepted ==> decoded.prev_present == (decoded.layout.prev_flag == 1),
        decoded.layout.accepted ==> decoded.root_present == (decoded.layout.root_flag == 1),
        decoded.layout.accepted ==> decoded.prev_bytes@
            == bytes@.subrange(2, 34),
        decoded.layout.accepted ==> decoded.root_bytes@ == bytes@.subrange(35, 67),
        decoded.layout.accepted ==> decoded.content@
            == bytes@.subrange(link_content_offset() as int, link_wire_width() as int),
{
    let layout = link_decode_header_core(bytes.clone());
    if !layout.accepted {
        LinkDecodedBytesCore {
            layout,
            prev_present: false,
            prev_bytes: Vec::new(),
            root_present: false,
            root_bytes: Vec::new(),
            content: Vec::new(),
        }
    } else {
        let prev_present = layout.prev_flag == 1;
        assert(bytes.len() == 107);
        let prev_bytes = copy_range_core(&bytes, 2, 34);

        let root_present = layout.root_flag == 1;
        let root_bytes = copy_range_core(&bytes, 35, 67);

        let content = copy_range_core(&bytes, 67, 107);
        LinkDecodedBytesCore {
            layout,
            prev_present,
            prev_bytes,
            root_present,
            root_bytes,
            content,
        }
    }
}

pub fn append_bytes_core(prefix: Vec<u8>, bytes: Vec<u8>) -> (out: Vec<u8>)
    ensures
        out@ == prefix@.add(bytes@),
{
    let mut out = prefix;
    let mut i: usize = 0;
    while i < bytes.len()
        invariant
            i <= bytes.len(),
            out@ == prefix@.add(bytes@.subrange(0, i as int)),
        decreases bytes.len() - i
    {
        out.push(bytes[i]);
        i += 1;
    }
    out
}

pub fn link_encode_bytes_core(
    prev_present: bool,
    prev_bytes: Vec<u8>,
    root_present: bool,
    root_bytes: Vec<u8>,
    content: Vec<u8>,
) -> (out: Vec<u8>)
    requires
        valid_fixed_id_slot(prev_present, prev_bytes@),
        valid_fixed_id_slot(root_present, root_bytes@),
        valid_fixed_content(content@),
    ensures
        out@ == link_encoded_bytes_spec(
            prev_present,
            prev_bytes@,
            root_present,
            root_bytes@,
            content@,
        ),
        out@.len() == link_wire_width(),
        canonical_link_bytes_spec(
            out@,
            prev_present,
            prev_bytes@,
            root_present,
            root_bytes@,
            content@,
    ),
{
    let mut out = Vec::new();
    out.push(1);
    out.push(if prev_present { 1 } else { 0 });
    out = append_bytes_core(out, prev_bytes.clone());
    out.push(if root_present { 1 } else { 0 });
    out = append_bytes_core(out, root_bytes.clone());
    append_bytes_core(out, content.clone())
}

// Projected Id Vector Kernels.
//
// Prove singleton and child id-vector construction: `[self]` and
// `parent + [self]`.

#[allow(clippy::vec_init_then_push)]
pub fn singleton_projected_ids_core(self_id: IdCore) -> (ids: Vec<IdCore>)
    ensures
        ids@ == singleton_projected_ids_spec(self_id),
        ids@.len() == 1,
        ids@[0] == self_id,
{
    let mut ids = Vec::new();
    ids.push(self_id);
    ids
}

pub fn child_projected_ids_core(parent_ids: Vec<IdCore>, self_id: IdCore) -> (ids: Vec<IdCore>)
    ensures
        ids@ == child_projected_ids_spec(parent_ids@, self_id),
        ids@.len() == parent_ids@.len() + 1,
        ids@[parent_ids@.len() as int] == self_id,
        ids@.subrange(0, parent_ids@.len() as int) == parent_ids@,
{
    let mut ids = parent_ids;
    ids.push(self_id);
    ids
}

// Projected Report Kernel.
//
// This executable kernel implements the report model used by runtime read-model
// updates. It is where complete root reports, complete child reports, and
// incomplete fallbacks become running code.
//
// The child case is the important one: completion requires a present complete
// same-root parent report and bounded counters. If those conditions fail, the
// result is incomplete and local to the current fact.
//
// This section proves that the read model can summarize chains without
// creating extra validity authority.

#[allow(clippy::unnecessary_cast)]
pub fn projected_report_core(
    link: LinkCore,
    validity: ValidityCore,
    parent: ParentReportCore,
) -> (report: ProjectedReportCore)
    ensures
        report == projected_report_spec(link, validity, parent),
        is_root(link) && validity == ValidityCore::Valid ==> root_report_is_complete_self(report, link),
        is_child(link) && validity == ValidityCore::Valid && report.complete
            ==> complete_child_report_extends_parent(report, parent, link),
{
    match (link.prev, link.root, validity) {
        (MaybeIdCore::None, MaybeIdCore::None, ValidityCore::Valid) => ProjectedReportCore {
            complete: true,
            root: link.self_id,
            depth: 0,
            length: 1,
            ids_len: 1,
            head: link.self_id,
        },
        (MaybeIdCore::Some(_parent), MaybeIdCore::Some(root), ValidityCore::Valid) => {
            if parent.present
                && parent.complete
                && id_eq(parent.root, root)
                && parent.depth < u64::MAX
                && parent.length < u64::MAX
                && parent.ids_len < u64::MAX
            {
                ProjectedReportCore {
                    complete: true,
                    root,
                    depth: (parent.depth + 1) as u64,
                    length: (parent.length + 1) as u64,
                    ids_len: (parent.ids_len + 1) as u64,
                    head: link.self_id,
                }
            } else {
                ProjectedReportCore {
                    complete: false,
                    root,
                    depth: 0,
                    length: 1,
                    ids_len: 1,
                    head: link.self_id,
                }
            }
        }
        _ => ProjectedReportCore {
            complete: false,
            root: fallback_root_core(link),
            depth: 0,
            length: 1,
            ids_len: 1,
            head: link.self_id,
        },
    }
}

// Projection Validity Kernel.
//
// This is the executable implementation of the projection validity model.
// Runtime projection calls this function after converting the owner-sensitive
// context lookup into `declared_parent_context`.
//
// The important guarantee is not just that the returned validity is correct.
// When the result is valid, the promoted statement is exactly the offer exposed
// by extraction. That connects extraction, context readiness, and promotion
// into one authority path.
//
// This kernel is the main proof target for user-visible validity behavior.

pub fn project_link_core(
    link: LinkCore,
    declared_parent_context: bool,
) -> (projection: LinkProjectionCore)
    ensures
        projection == projection_spec(link, declared_parent_context),
        projection.update_owner == link.self_id,
        is_root(link) ==> (
            projection.validity == ValidityCore::Valid
                && statement_is_self_root(projection.statement, link.self_id)
        ),
        is_malformed(link) ==> (
            projection.validity == ValidityCore::Invalid
                && projection.statement == MaybeStatementCore::None
        ),
        projection.validity == ValidityCore::Valid && is_child(link) ==> declared_parent_context,
        projection.validity == ValidityCore::Valid ==> projection.statement == extraction_spec(link).offer,
        projection.validity == ValidityCore::Valid ==> projection.statement != MaybeStatementCore::None,
{
    match link_shape_core(link) {
        LinkShapeCore::Root => LinkProjectionCore {
            validity: ValidityCore::Valid,
            update_owner: link.self_id,
            statement: link_statement_core(link.self_id, link.self_id),
        },
        LinkShapeCore::Child(_parent, root) => {
            if declared_parent_context {
                LinkProjectionCore {
                    validity: ValidityCore::Valid,
                    update_owner: link.self_id,
                    statement: link_statement_core(link.self_id, root),
                }
            } else {
                LinkProjectionCore {
                    validity: ValidityCore::Invalid,
                    update_owner: link.self_id,
                    statement: MaybeStatementCore::None,
                }
            }
        }
        LinkShapeCore::Malformed => LinkProjectionCore {
            validity: ValidityCore::Invalid,
            update_owner: link.self_id,
            statement: MaybeStatementCore::None,
        },
    }
}

// Emitted-Fact Kernel.
//
// Link projection currently emits no raw facts; authority comes only from
// promoted offers for the projected owner.

pub fn link_emitted_fact_count_core() -> (count: usize)
    ensures
        count == 0,
{
    0
}

// === Lemmas ===
//
// Role: expose named proof facts used by documentation, tests, and future
// proofs.
// Invariants covered: ownership, same-root preservation, malformed behavior,
// report shape, codec rejection, and composition.
// Phase: theorem surface. Kernels prove behavior; lemmas package the reusable
// conclusions.
// Correctness narrative: these are the named reasons a reader can cite when
// asking why a policy bullet follows from the code.

// Projection Lemmas.
//
// Root projection emits exactly self/root validity evidence.

pub proof fn root_projection_emits_self_root(link: LinkCore)
    requires
        is_root(link),
    ensures
        projection_spec(link, false).validity == ValidityCore::Valid,
        statement_is_self_root(projection_spec(link, false).statement, link.self_id),
{
}

// Output Ownership Lemmas.
//
// Projection updates are owned by the projected link id.

pub proof fn projection_update_owner_is_self(link: LinkCore, declared_parent_context: bool)
    ensures
        projection_spec(link, declared_parent_context).update_owner == link.self_id,
{
}

// Construction Lemma.
//
// Construction cannot assign id, edges, or validity.

pub proof fn link_from_params_constructs_only_link_fields(prev: MaybeIdCore, root: MaybeIdCore)
    ensures
        link_from_params_spec(prev, root).prev == prev,
        link_from_params_spec(prev, root).root == root,
        !link_from_params_spec(prev, root).assigns_id,
        !link_from_params_spec(prev, root).assigns_edges,
        !link_from_params_spec(prev, root).assigns_validity,
{
}

// Update Application Lemma.
//
// Apply-update is insert/ignore by owner id.

pub proof fn apply_update_is_insert_ignore_by_link_id(
    owner: IdCore,
    seen_present: bool,
    projected_present: bool,
)
    ensures
        link_update_apply_spec(owner, seen_present, projected_present).seen_key == owner,
        link_update_apply_spec(owner, seen_present, projected_present).projected_key == owner,
        link_update_apply_spec(owner, seen_present, projected_present).insert_seen == !seen_present,
        link_update_apply_spec(owner, seen_present, projected_present).insert_projected == !projected_present,
{
}

// Codec Lemmas.
//
// Canonical byte construction, accepted layout, and rejection cases are
// explicit theorem facts.

pub proof fn canonical_link_bytes_round_trip(
    prev_present: bool,
    prev_bytes: Seq<u8>,
    root_present: bool,
    root_bytes: Seq<u8>,
    content: Seq<u8>,
)
    requires
        valid_fixed_id_slot(prev_present, prev_bytes),
        valid_fixed_id_slot(root_present, root_bytes),
        valid_fixed_content(content),
    ensures
        canonical_link_bytes_spec(
            link_encoded_bytes_spec(
                prev_present,
                prev_bytes,
                root_present,
                root_bytes,
                content,
            ),
            prev_present,
            prev_bytes,
            root_present,
            root_bytes,
            content,
        ),
{
}

pub proof fn codec_layout_rejects_bad_tag(
    tag: u8,
    prev_flag: u8,
    root_flag: u8,
    input_len: u64,
)
    requires
        tag != tag_link_core(),
    ensures
        !link_codec_layout_spec(tag, prev_flag, root_flag, input_len).accepted,
{
}

pub proof fn codec_layout_rejects_bad_flags(
    prev_flag: u8,
    root_flag: u8,
    input_len: u64,
)
    requires
        !valid_codec_flag(prev_flag) || !valid_codec_flag(root_flag),
    ensures
        !link_codec_layout_spec(tag_link_core(), prev_flag, root_flag, input_len).accepted,
{
}

pub proof fn codec_layout_rejects_truncation(
    prev_flag: u8,
    root_flag: u8,
    input_len: u64,
)
    requires
        valid_codec_flag(prev_flag),
        valid_codec_flag(root_flag),
        input_len < link_wire_width(),
    ensures
        !link_codec_layout_spec(tag_link_core(), prev_flag, root_flag, input_len).accepted,
{
}

pub proof fn codec_layout_rejects_extra_bytes(
    prev_flag: u8,
    root_flag: u8,
    input_len: u64,
)
    requires
        valid_codec_flag(prev_flag),
        valid_codec_flag(root_flag),
        input_len > link_wire_width(),
    ensures
        !link_codec_layout_spec(tag_link_core(), prev_flag, root_flag, input_len).accepted,
{
}

pub proof fn decode_header_accepts_only_canonical_layout(bytes: Seq<u8>)
    ensures
        link_decode_header_spec(bytes).accepted ==> link_decode_header_spec(bytes).tag == tag_link_core(),
        link_decode_header_spec(bytes).accepted ==> valid_codec_flag(link_decode_header_spec(bytes).prev_flag),
        link_decode_header_spec(bytes).accepted ==> valid_codec_flag(link_decode_header_spec(bytes).root_flag),
        link_decode_header_spec(bytes).accepted ==> link_decode_header_spec(bytes).input_len == link_wire_width(),
        link_decode_header_spec(bytes).accepted ==> link_decode_header_spec(bytes).content_offset == link_content_offset(),
{
}

// Projected Id Vector Lemmas.
//
// Projected id vectors are exactly singleton self or parent plus self.

pub proof fn singleton_projected_ids_are_exact(self_id: IdCore)
    ensures
        singleton_projected_ids_spec(self_id).len() == 1,
        singleton_projected_ids_spec(self_id)[0] == self_id,
{
}

pub proof fn child_projected_ids_are_parent_plus_self(parent_ids: Seq<IdCore>, self_id: IdCore)
    ensures
        child_projected_ids_spec(parent_ids, self_id).len() == parent_ids.len() + 1,
        child_projected_ids_spec(parent_ids, self_id)[parent_ids.len() as int] == self_id,
        child_projected_ids_spec(parent_ids, self_id).subrange(0, parent_ids.len() as int) == parent_ids,
{
}

// Composition Lemmas.
//
// Root chains start at anchors; child links extend same-root chains; replay
// preserves supplied validated same-root chains. The recorded-dependency
// lemmas then import core provenance to turn those local shapes into
// transitive validity facts: every recorded parent provider is valid, and a
// bounded decoded-world walk preserves that fact recursively.

pub proof fn root_link_chain_to_anchor(link: LinkCore)
    requires
        is_root(link),
        projection_spec(link, false).validity == ValidityCore::Valid,
    ensures
        link_chain_to_anchor(seq![link], link.self_id),
{
}

pub proof fn child_extends_link_chain(
    parent_chain: Seq<LinkCore>,
    child: LinkCore,
    root: IdCore,
)
    requires
        link_chain_to_anchor(parent_chain, root),
        is_child(child),
        child.prev == MaybeIdCore::Some(chain_head_id(parent_chain)),
        child.root == MaybeIdCore::Some(root),
        projection_spec(child, true).validity == ValidityCore::Valid,
    ensures
        link_chain_to_anchor(parent_chain.push(child), root),
{
    assert(parent_chain.len() > 0);
    assert(parent_chain.push(child).len() > 1);
    assert(parent_chain.push(child).subrange(0, parent_chain.push(child).len() - 1) =~= parent_chain);
    assert(parent_chain.push(child)[parent_chain.push(child).len() - 1] == child);
}

pub proof fn replay_preserves_supplied_link_chain_to_anchor(
    state: crate::core::engine::EngineStateCore,
    transitions: Seq<crate::core::engine::EngineTransitionCore>,
    chain: Seq<LinkCore>,
    root: IdCore,
)
    requires
        crate::core::engine::engine_invariant(state),
        crate::core::engine::transition_trace_preconditions(state, transitions),
        link_chain_to_anchor(chain, root),
        chain_contains_validated_link_statements(
            crate::core::engine::apply_transition_trace(state, transitions),
            chain,
            root,
        ),
    ensures
        crate::core::engine::engine_invariant(crate::core::engine::apply_transition_trace(
            state,
            transitions,
        )),
        link_chain_to_anchor(chain, root),
        chain_contains_validated_link_statements(
            crate::core::engine::apply_transition_trace(state, transitions),
            chain,
            root,
        ),
{
    crate::core::play::replay_reports_engine_validity(state, transitions);
}

pub proof fn core_recorded_link_chain_has_only_valid_links(
    state: crate::core::engine::EngineStateCore,
    chain: Seq<LinkCore>,
    root: IdCore,
)
    requires
        crate::core::engine::engine_invariant(state),
        link_chain_to_anchor(chain, root),
        chain_contains_validated_link_statements(state, chain, root),
        chain_dependencies_recorded_in_core(state, chain, root),
    ensures
        forall |i: int| 0 <= i < chain.len() ==>
            crate::core::engine::contains_id(
                state.valid,
                engine_id_for_link_id(#[trigger] chain[i].self_id),
            ),
        forall |i: int| 1 <= i < chain.len() ==>
            crate::core::engine::contains_id(
                state.valid,
                engine_id_for_link_id(#[trigger] chain[i - 1].self_id),
            )
                && crate::core::engine::validated_offer_for(
                    state.validated,
                    engine_id_for_link_id(chain[i - 1].self_id),
                    link_statement_addr_core(chain[i - 1].self_id, root),
                ),
{
    assert forall |i: int| 0 <= i < chain.len() implies
        crate::core::engine::contains_id(
            state.valid,
            engine_id_for_link_id(#[trigger] chain[i].self_id),
        )
    by {
        assert(crate::core::engine::validated_offer_for(
            state.validated,
            engine_id_for_link_id(chain[i].self_id),
            link_statement_addr_core(chain[i].self_id, root),
        ));
        validated_link_offer_statement_to_owner_from_engine(state, chain[i].self_id, root);
    }
    assert forall |i: int| 1 <= i < chain.len() implies
        crate::core::engine::contains_id(
            state.valid,
            engine_id_for_link_id(#[trigger] chain[i - 1].self_id),
        )
            && crate::core::engine::validated_offer_for(
                state.validated,
                engine_id_for_link_id(chain[i - 1].self_id),
                link_statement_addr_core(chain[i - 1].self_id, root),
            )
    by {
        assert(crate::core::engine::dependency_edge_for(
            state.dependencies,
            engine_id_for_link_id(chain[i].self_id),
            engine_id_for_link_id(chain[i - 1].self_id),
            link_statement_addr_core(chain[i - 1].self_id, root),
        ));
        crate::core::engine::engine_dependency_edge_has_valid_provider(
            state,
            engine_id_for_link_id(chain[i].self_id),
            engine_id_for_link_id(chain[i - 1].self_id),
            link_statement_addr_core(chain[i - 1].self_id, root),
        );
    }
}

pub proof fn derivable_link_has_transitive_validity(
    state: crate::core::engine::EngineStateCore,
    world: Seq<LinkCore>,
    link: LinkCore,
    root: IdCore,
    fuel: nat,
)
    requires
        crate::core::engine::engine_invariant(state),
        link_derivable_from_recorded_dependencies(state, world, link, root, fuel),
    ensures
        link_transitive_validity_closure(state, world, link, root, fuel),
    decreases fuel,
{
    assert(fuel > 0);
    assert(crate::core::engine::validated_offer_for(
        state.validated,
        engine_id_for_link_id(link.self_id),
        link_statement_addr_core(link.self_id, root),
    ));
    validated_link_offer_statement_to_owner_from_engine(state, link.self_id, root);

    match (link.prev, link.root) {
        (MaybeIdCore::None, MaybeIdCore::None) => {
            assert(link.self_id == root);
        }
        (MaybeIdCore::Some(parent_id), MaybeIdCore::Some(_claimed_root)) => {
            let parent = choose |parent: LinkCore|
                decoded_world_contains_link(world, parent_id, parent)
                    && crate::core::engine::dependency_edge_for(
                        state.dependencies,
                        engine_id_for_link_id(link.self_id),
                        engine_id_for_link_id(parent_id),
                        link_statement_addr_core(parent_id, root),
                    )
                    && link_derivable_from_recorded_dependencies(
                        state,
                        world,
                        parent,
                        root,
                        (fuel - 1) as nat,
                    );

            crate::core::engine::engine_dependency_edge_has_valid_provider(
                state,
                engine_id_for_link_id(link.self_id),
                engine_id_for_link_id(parent_id),
                link_statement_addr_core(parent_id, root),
            );
            derivable_link_has_transitive_validity(state, world, parent, root, (fuel - 1) as nat);

            assert(exists |ancestor: LinkCore|
                decoded_world_contains_link(world, parent_id, ancestor)
                    && crate::core::engine::dependency_edge_for(
                        state.dependencies,
                        engine_id_for_link_id(link.self_id),
                        engine_id_for_link_id(parent_id),
                        link_statement_addr_core(parent_id, root),
                    )
                    && crate::core::engine::contains_id(
                        state.valid,
                        engine_id_for_link_id(parent_id),
                    )
                    && crate::core::engine::validated_offer_for(
                        state.validated,
                        engine_id_for_link_id(parent_id),
                        link_statement_addr_core(parent_id, root),
                    )
                    && link_transitive_validity_closure(
                        state,
                        world,
                        ancestor,
                        root,
                        (fuel - 1) as nat,
                    )
            );
        }
        _ => {
            assert(false);
        }
    }
}

// Extraction Lemmas.
//
// Child extraction asserts same-root offer and same-root parent need.

pub proof fn child_extraction_offer_and_need_same_root(
    self_id: IdCore,
    parent_id: IdCore,
    root_id: IdCore,
)
    ensures
        ({
            let link = LinkCore {
                self_id,
                prev: MaybeIdCore::Some(parent_id),
                root: MaybeIdCore::Some(root_id),
            };
            let extraction = extraction_spec(link);
            extraction.offer == MaybeStatementCore::Some(LinkStatementCore {
                link_id: self_id,
                root_id,
            }) && extraction.need == MaybeStatementCore::Some(LinkStatementCore {
                link_id: parent_id,
                root_id,
            })
        }),
{
}

// Projection Statement Lemmas.
//
// Valid projected statements are owned by the projected link and match
// extracted offers.

pub proof fn valid_projection_statement_owned_by_projected_link(
    link: LinkCore,
    declared_parent_context: bool,
)
    requires
        projection_spec(link, declared_parent_context).validity == ValidityCore::Valid,
    ensures
        match projection_spec(link, declared_parent_context).statement {
            MaybeStatementCore::Some(statement) => statement.link_id == link.self_id,
            MaybeStatementCore::None => false,
        },
{
}

pub proof fn valid_projection_statement_to_owner_and_root(
    link: LinkCore,
    declared_parent_context: bool,
)
    requires
        projection_spec(link, declared_parent_context).validity == ValidityCore::Valid,
    ensures
        match (
            projection_spec(link, declared_parent_context).statement,
            extraction_spec(link).offer,
        ) {
            (MaybeStatementCore::Some(projected), MaybeStatementCore::Some(extracted)) => {
                projected.link_id == link.self_id
                    && extracted.link_id == link.self_id
                    && projected.root_id == extracted.root_id
            }
            _ => false,
        },
{
}

pub proof fn validated_link_offer_statement_to_owner_from_engine(
    state: crate::core::engine::EngineStateCore,
    link_id: IdCore,
    root_id: IdCore,
)
    requires
        crate::core::engine::engine_invariant(state),
        crate::core::engine::validated_offer_for(
            state.validated,
            engine_id_for_link_id(link_id),
            link_statement_addr_core(link_id, root_id),
        ),
    ensures
        crate::core::engine::contains_id(state.valid, engine_id_for_link_id(link_id)),
        crate::core::engine::asserted_offer_for(
            state.asserted,
            engine_id_for_link_id(link_id),
            link_statement_addr_core(link_id, root_id),
        ),
{
    let owner = engine_id_for_link_id(link_id);
    let addr = link_statement_addr_core(link_id, root_id);
    crate::core::engine::engine_validated_offer_for_has_valid_owner(state, owner, addr);
}

// Malformed Shape Lemmas.
//
// Malformed shapes are invalid and extract no edges.

pub proof fn malformed_projection_is_invalid(link: LinkCore, declared_parent_context: bool)
    requires
        is_malformed(link),
    ensures
        projection_spec(link, declared_parent_context).validity == ValidityCore::Invalid,
        projection_spec(link, declared_parent_context).statement == MaybeStatementCore::None,
{
}

pub proof fn malformed_extraction_is_empty(link: LinkCore)
    requires
        is_malformed(link),
    ensures
        extraction_spec(link).offer == MaybeStatementCore::None,
        extraction_spec(link).need == MaybeStatementCore::None,
{
}

// Projected Report Lemmas.
//
// Complete root reports are self-complete; complete child reports require a
// complete same-root parent and extend its counters/id path.

pub proof fn root_projected_report_is_complete_self(link: LinkCore)
    requires
        is_root(link),
    ensures
        root_report_is_complete_self(
            projected_report_spec(link, ValidityCore::Valid, absent_parent_report_spec(link.self_id)),
            link,
        ),
{
}

pub proof fn complete_child_report_requires_complete_same_root_parent(
    link: LinkCore,
    parent: ParentReportCore,
)
    requires
        is_child(link),
        projected_report_spec(link, ValidityCore::Valid, parent).complete,
    ensures
        complete_child_report_extends_parent(
            projected_report_spec(link, ValidityCore::Valid, parent),
            parent,
            link,
        ),
{
}

pub proof fn valid_child_requires_validated_same_root_parent(
    link: LinkCore,
    declared_parent_context: bool,
)
    requires
        is_child(link),
        projection_spec(link, declared_parent_context).validity == ValidityCore::Valid,
    ensures
        declared_parent_context,
{
}

pub proof fn valid_child_requires_declared_parent_context(
    link: LinkCore,
    declared_parent_context: bool,
)
    requires
        is_child(link),
        projection_spec(link, declared_parent_context).validity == ValidityCore::Valid,
    ensures
        declared_parent_context,
{
}

pub proof fn valid_child_projection_uses_declared_context_and_emits_self_offer(
    self_id: IdCore,
    parent_id: IdCore,
    root_id: IdCore,
    declared_parent_context: bool,
)
    requires
        projection_spec(
            LinkCore {
                self_id,
                prev: MaybeIdCore::Some(parent_id),
                root: MaybeIdCore::Some(root_id),
            },
            declared_parent_context,
        ).validity == ValidityCore::Valid,
    ensures
        declared_parent_context,
        extraction_spec(LinkCore {
            self_id,
            prev: MaybeIdCore::Some(parent_id),
            root: MaybeIdCore::Some(root_id),
        }).need == MaybeStatementCore::Some(LinkStatementCore {
            link_id: parent_id,
            root_id,
        }),
        extraction_spec(LinkCore {
            self_id,
            prev: MaybeIdCore::Some(parent_id),
            root: MaybeIdCore::Some(root_id),
        }).offer == MaybeStatementCore::Some(LinkStatementCore {
            link_id: self_id,
            root_id,
        }),
        projection_spec(
            LinkCore {
                self_id,
                prev: MaybeIdCore::Some(parent_id),
                root: MaybeIdCore::Some(root_id),
            },
            declared_parent_context,
        ).statement == extraction_spec(LinkCore {
            self_id,
            prev: MaybeIdCore::Some(parent_id),
            root: MaybeIdCore::Some(root_id),
        }).offer,
{
}

pub proof fn valid_projection_statement_equals_extracted_offer(
    link: LinkCore,
    declared_parent_context: bool,
)
    requires
        projection_spec(link, declared_parent_context).validity == ValidityCore::Valid,
    ensures
        projection_spec(link, declared_parent_context).statement == extraction_spec(link).offer,
        projection_spec(link, declared_parent_context).statement != MaybeStatementCore::None,
{
}

pub proof fn valid_child_preserves_claimed_root(
    self_id: IdCore,
    parent_id: IdCore,
    root_id: IdCore,
)
    ensures
        ({
            let link = LinkCore {
                self_id,
                prev: MaybeIdCore::Some(parent_id),
                root: MaybeIdCore::Some(root_id),
            };
            let projection = projection_spec(link, true);
            projection.validity == ValidityCore::Valid
                && projection.update_owner == self_id
                && statement_is_self_claimed_root(projection.statement, self_id, root_id)
        }),
{
}

pub proof fn invalid_child_emits_no_statement(
    self_id: IdCore,
    parent_id: IdCore,
    root_id: IdCore,
)
    ensures
        ({
            let link = LinkCore {
                self_id,
                prev: MaybeIdCore::Some(parent_id),
                root: MaybeIdCore::Some(root_id),
            };
            let projection = projection_spec(link, false);
            projection.validity == ValidityCore::Invalid
                && projection.statement == MaybeStatementCore::None
        }),
{
}

} // verus!

// === Runtime Implementation ===
//
// Role: real Rust behavior, routed through verified kernels.
// Invariants covered: user-facing behavior claims observable from
// construction, codec, extraction, projection, and read-model updates.
// Phase: runtime. This is where the proof story reconnects to actual app
// execution.
// Correctness narrative: runtime code stays small because decisions are made by
// kernels whose specs and lemmas were established above.

// Runtime Construction.
//
// Primary runtime function: `link_from_params`.
// Proof handlers: `link_from_params_spec`, `link_from_params_core`, and
// `link_from_params_constructs_only_link_fields`.
// Builds `Link` from command parameters and calls the construction kernel to
// keep authority out of app inputs.

/// Deterministic constructor from command parameters to the typed link fact.
pub fn link_from_params(at: u64, prev: Option<FactId>, root: Option<FactId>, label: &str) -> Link {
    let construction =
        link_from_params_core(maybe_fact_id_to_core(prev), maybe_fact_id_to_core(root));
    debug_assert!(!construction.assigns_id);
    debug_assert!(!construction.assigns_edges);
    debug_assert!(!construction.assigns_validity);
    let content = fixed_link_content(at, label);
    Link {
        content,
        prev: maybe_core_to_fact_id(construction.prev),
        root: maybe_core_to_fact_id(construction.root),
    }
}

// Runtime Canonical Codec.
//
// Primary runtime functions: `LinkProjector::encode`, `LinkProjector::decode`,
// and `link_id`.
// Proof handlers: `codec_flag_*`, `link_codec_layout_*`, and the codec layout
// rejection lemmas.
// Computes ids from canonical bytes and routes encode/decode through verified
// codec kernels.

pub fn link_id(l: &Link) -> FactId {
    fact_id(&LinkProjector::encode(l))
}

pub fn fixed_link_content(at: u64, label: &str) -> [u8; LINK_CONTENT_BYTES] {
    let mut content = [0u8; LINK_CONTENT_BYTES];
    content[0..8].copy_from_slice(&at.to_le_bytes());
    content[8..40].copy_from_slice(&fact_id(label.as_bytes()));
    content
}

// Runtime Extraction.
//
// Primary runtime functions: `link_edges`, `link_semantic_root`, and
// `valid_link_key`.
// Proof handlers: `extraction_spec`, `extract_link_core`,
// `child_extraction_offer_and_need_same_root`, and
// `malformed_extraction_is_empty`.
// Converts extracted proof statements into runtime offer/need edges.

pub fn link_edges(l: &Link) -> Vec<Offer<Asserted>> {
    let extraction = extract_link_core(link_core_for(link_id(l), l.prev, l.root));
    let mut edges = vec![];
    if let MaybeStatementCore::Some(statement) = extraction.offer {
        edges.push(Offer::offer(
            LINK,
            valid_link_key(
                core_to_fact_id(statement.link_id),
                core_to_fact_id(statement.root_id),
            ),
        ));
    }
    if let MaybeStatementCore::Some(statement) = extraction.need {
        edges.push(Offer::need(
            LINK,
            valid_link_key(
                core_to_fact_id(statement.link_id),
                core_to_fact_id(statement.root_id),
            ),
        ));
    }
    edges
}

pub fn link_semantic_root(l: &Link) -> Option<FactId> {
    let extraction = extract_link_core(link_core_for(link_id(l), l.prev, l.root));
    match extraction.offer {
        MaybeStatementCore::Some(statement) => Some(core_to_fact_id(statement.root_id)),
        MaybeStatementCore::None => None,
    }
}

pub fn valid_link_key(link_id: FactId, root_id: FactId) -> Key {
    let mut bytes = Vec::with_capacity(16 + 64);
    bytes.extend_from_slice(b"link.valid.v1\0");
    bytes.extend_from_slice(&link_id);
    bytes.extend_from_slice(&root_id);
    Key(fact_id(&bytes))
}

// Runtime Projection Validity.
//
// Primary runtime functions: `LinkProjector::project`, `link_project_decision`,
// and `link_project_validity`.
// Proof handlers: `projection_spec`, `project_link_core`, and the root/child/
// malformed projection lemmas.
// Converts runtime parent-context lookup into the proof kernel's validity
// input.

pub fn link_project_decision(
    id: FactId,
    l: &Link,
    declared_parent_context: bool,
) -> LinkProjectionCore {
    project_link_core(link_core_for(id, l.prev, l.root), declared_parent_context)
}

pub fn link_project_validity(l: &Link, declared_parent_context: bool) -> Validity {
    let projection = link_project_decision(link_id(l), l, declared_parent_context);
    validity_from_core(projection.validity)
}

// Runtime Output And Read Model.
//
// Primary runtime functions: `projected_link_state`,
// `incomplete_projected_link`, `LinkProjector::update_owner`, and
// `LinkProjector::apply_update`.
// Proof handlers: `projected_report_*`, `link_update_apply_*`,
// `singleton_projected_ids_*`, `child_projected_ids_*`, and
// `link_emitted_fact_count_core`.
//
// This is where projection consequences become `LinkState` entries. It calls
// the projected-report and id-vector kernels instead of rebuilding
// proof-sensitive shape in ordinary Rust.
//
// The runtime behavior is intentionally conservative: every projection writes
// only the current fact's entry, complete child entries extend an already
// complete same-root parent report, and incomplete entries remain singleton
// observations.
//
// This section is the user-facing read-model story: what users can inspect
// after projection, and why that state is scoped to the projected fact.

fn projected_root_or_fallback(id: FactId, l: &Link) -> FactId {
    link_semantic_root(l).or(l.root).unwrap_or(id)
}

fn projected_ids_singleton(id: FactId) -> Vec<FactId> {
    let core_ids = singleton_projected_ids_core(fact_id_to_core(id));
    debug_assert_eq!(core_ids.len(), 1);
    debug_assert_eq!(core_ids.first().copied().map(core_to_fact_id), Some(id));
    core_ids.into_iter().map(core_to_fact_id).collect()
}

fn projected_ids_child(parent_ids: &[FactId], id: FactId) -> Vec<FactId> {
    let parent_core_ids: Vec<IdCore> = parent_ids.iter().copied().map(fact_id_to_core).collect();
    let parent_len = parent_core_ids.len();
    let core_ids = child_projected_ids_core(parent_core_ids, fact_id_to_core(id));
    debug_assert_eq!(core_ids.len(), parent_len + 1);
    debug_assert_eq!(core_ids.last().copied().map(core_to_fact_id), Some(id));
    core_ids.into_iter().map(core_to_fact_id).collect()
}

fn incomplete_projected_link(id: FactId, l: &Link) -> ProjectedLink {
    ProjectedLink {
        complete: false,
        root: projected_root_or_fallback(id, l),
        depth: 0,
        length: 1,
        ids: projected_ids_singleton(id),
    }
}

fn projected_link_state(id: FactId, l: &Link, validity: Validity, st: &LinkState) -> ProjectedLink {
    let link = link_core_for(id, l.prev, l.root);
    let validity_core = validity_to_core(validity);
    match (l.prev, l.root, validity) {
        (None, None, Validity::Valid) => {
            let report = projected_report_core(
                link,
                validity_core,
                ParentReportCore {
                    present: false,
                    complete: false,
                    root: fact_id_to_core(id),
                    depth: 0,
                    length: 0,
                    ids_len: 0,
                },
            );
            ProjectedLink {
                complete: report.complete,
                root: core_to_fact_id(report.root),
                depth: report.depth,
                length: report.length,
                ids: projected_ids_singleton(id),
            }
        }
        (Some(parent), Some(_root), Validity::Valid) => {
            let Some(parent_state) = st.projected.get(&parent) else {
                return incomplete_projected_link(id, l);
            };
            let Ok(parent_ids_len) = u64::try_from(parent_state.ids.len()) else {
                return incomplete_projected_link(id, l);
            };
            let report = projected_report_core(
                link,
                validity_core,
                ParentReportCore {
                    present: true,
                    complete: parent_state.complete,
                    root: fact_id_to_core(parent_state.root),
                    depth: parent_state.depth,
                    length: parent_state.length,
                    ids_len: parent_ids_len,
                },
            );
            if !report.complete {
                return incomplete_projected_link(id, l);
            }
            let ids = projected_ids_child(&parent_state.ids, id);
            debug_assert_eq!(u64::try_from(ids.len()).ok(), Some(report.ids_len));
            debug_assert_eq!(core_to_fact_id(report.head), id);
            ProjectedLink {
                complete: true,
                root: core_to_fact_id(report.root),
                depth: report.depth,
                length: report.length,
                ids,
            }
        }
        _ => incomplete_projected_link(id, l),
    }
}

fn optional_id_bytes(id: Option<FactId>) -> Vec<u8> {
    id.map(|id| id.to_vec()).unwrap_or_else(|| vec![0; 32])
}

fn is_zero_id_slot(bytes: &[u8]) -> bool {
    bytes.iter().all(|byte| *byte == 0)
}

// === Wiring And Boundary ===
//
// Role: connect the fact-family implementation to the generic `Projector`
// trait and convert runtime ids/enums to Verus-visible ids/enums.
// Invariants covered: no emitted-fact authority leak, update ownership,
// context-gated projection, and runtime/proof boundary consistency.
// Phase: integration.
// Correctness narrative: this is the only place where the generic engine calls
// into link semantics; every method delegates back to the named phases above.

// Projector Trait Wiring.
//
// These methods are the engine-facing boundary for link semantics. The generic
// engine knows how to admit, index, validate, and apply updates; this trait
// implementation supplies the link-specific codec, extraction, projection, and
// update behavior.
//
// The methods should stay thin. Their job is to route runtime values through
// the named kernels above, convert Verus-visible results back into runtime
// values, and avoid adding hidden authority at the boundary.
//
// This section closes the correctness narrative: the earlier models and
// kernels matter because the engine reaches link behavior through exactly these
// calls.

impl Projector for LinkProjector {
    type Item = Link;
    type State = LinkState;
    type Update = LinkUpdate;

    // Canonical layout: tag | has_prev | prev[32] | has_root | root[32] | content[40].
    fn encode(l: &Link) -> Vec<u8> {
        let prev_flag = codec_flag_core(maybe_fact_id_to_core(l.prev));
        let root_flag = codec_flag_core(maybe_fact_id_to_core(l.root));
        let b = link_encode_bytes_core(
            l.prev.is_some(),
            optional_id_bytes(l.prev),
            l.root.is_some(),
            optional_id_bytes(l.root),
            l.content.to_vec(),
        );
        let input_len = u64::try_from(b.len()).unwrap_or(u64::MAX);
        let layout = link_codec_layout_core(TAG_LINK, prev_flag, root_flag, input_len);
        debug_assert!(layout.accepted);
        b
    }

    fn decode(b: &[u8]) -> Result<Link, String> {
        if b.first() != Some(&TAG_LINK) {
            return Err("not a link fact".to_string());
        }
        let decoded = link_decode_bytes_core(b.to_vec());
        if !decoded.layout.accepted {
            return Err("malformed link codec".to_string());
        }
        let prev = if decoded.prev_present {
            let p: FactId = decoded
                .prev_bytes
                .as_slice()
                .try_into()
                .map_err(|_| "bad prev".to_string())?;
            Some(p)
        } else {
            if !is_zero_id_slot(&decoded.prev_bytes) {
                return Err("nonzero prev padding".to_string());
            }
            None
        };
        let root = if decoded.root_present {
            let root: FactId = decoded
                .root_bytes
                .as_slice()
                .try_into()
                .map_err(|_| "bad root".to_string())?;
            Some(root)
        } else {
            if !is_zero_id_slot(&decoded.root_bytes) {
                return Err("nonzero root padding".to_string());
            }
            None
        };
        let content: [u8; LINK_CONTENT_BYTES] = decoded
            .content
            .as_slice()
            .try_into()
            .map_err(|_| "bad fixed link content".to_string())?;
        debug_assert_eq!(
            codec_flag_core(maybe_fact_id_to_core(prev)),
            decoded.layout.prev_flag
        );
        debug_assert_eq!(
            codec_flag_core(maybe_fact_id_to_core(root)),
            decoded.layout.root_flag
        );
        Ok(Link {
            prev,
            root,
            content,
        })
    }

    fn extract(l: &Link) -> Vec<Offer<Asserted>> {
        link_edges(l)
    }

    fn project(item: &Admitted<Link>, ctx: Context) -> ProjectOutcome<LinkUpdate> {
        let declared_parent_context = match (item.item().prev, item.item().root) {
            (Some(parent), Some(root)) => {
                ctx.has_offer_from(parent, LINK, &valid_link_key(parent, root))
            }
            _ => false,
        };
        let projection = link_project_decision(item.id(), item.item(), declared_parent_context);
        let validity = validity_from_core(projection.validity);
        ProjectOutcome {
            validity,
            emitted: Vec::with_capacity(link_emitted_fact_count_core()),
            updates: vec![LinkUpdate {
                id: core_to_fact_id(projection.update_owner),
                link: item.item().clone(),
                validity,
            }],
        }
    }

    fn update_owner(update: &LinkUpdate) -> FactId {
        update.id
    }

    fn apply_update(st: &mut LinkState, update: LinkUpdate) {
        let decision = link_update_apply_core(
            fact_id_to_core(update.id),
            st.seen.contains_key(&update.id),
            st.projected.contains_key(&update.id),
        );
        let seen_key = core_to_fact_id(decision.seen_key);
        let projected_key = core_to_fact_id(decision.projected_key);
        debug_assert_eq!(seen_key, update.id);
        debug_assert_eq!(projected_key, update.id);
        if decision.insert_seen {
            st.seen.insert(seen_key, update.validity);
        }
        if decision.insert_projected {
            let projected = projected_link_state(update.id, &update.link, update.validity, st);
            st.projected.insert(projected_key, projected);
        }
    }
}

// Runtime Bridge Helpers.
//
// Runtime code uses `[u8; 32]` fact ids and core typestates. The proof kernels
// use small Verus-visible ids and enums. These conversions keep that boundary
// explicit and local to this file.
// Keeps Verus-visible representation changes contained in this file.

fn chunk_u64(id: &FactId, offset: usize) -> u64 {
    u64::from_le_bytes([
        id[offset],
        id[offset + 1],
        id[offset + 2],
        id[offset + 3],
        id[offset + 4],
        id[offset + 5],
        id[offset + 6],
        id[offset + 7],
    ])
}

pub fn fact_id_to_core(id: FactId) -> IdCore {
    IdCore {
        w0: chunk_u64(&id, 0),
        w1: chunk_u64(&id, 8),
        w2: chunk_u64(&id, 16),
        w3: chunk_u64(&id, 24),
    }
}

pub fn core_to_fact_id(id: IdCore) -> FactId {
    let mut out = [0; 32];
    out[0..8].copy_from_slice(&id.w0.to_le_bytes());
    out[8..16].copy_from_slice(&id.w1.to_le_bytes());
    out[16..24].copy_from_slice(&id.w2.to_le_bytes());
    out[24..32].copy_from_slice(&id.w3.to_le_bytes());
    out
}

pub fn link_core_for(self_id: FactId, prev: Option<FactId>, root: Option<FactId>) -> LinkCore {
    LinkCore {
        self_id: fact_id_to_core(self_id),
        prev: maybe_fact_id_to_core(prev),
        root: maybe_fact_id_to_core(root),
    }
}

pub fn maybe_fact_id_to_core(id: Option<FactId>) -> MaybeIdCore {
    match id {
        Some(id) => MaybeIdCore::Some(fact_id_to_core(id)),
        None => MaybeIdCore::None,
    }
}

pub fn maybe_core_to_fact_id(id: MaybeIdCore) -> Option<FactId> {
    match id {
        MaybeIdCore::Some(id) => Some(core_to_fact_id(id)),
        MaybeIdCore::None => None,
    }
}

pub fn validity_from_core(validity: ValidityCore) -> crate::core::typestate::Validity {
    match validity {
        ValidityCore::Valid => crate::core::typestate::Validity::Valid,
        ValidityCore::Invalid => crate::core::typestate::Validity::Invalid,
    }
}

pub fn validity_to_core(validity: crate::core::typestate::Validity) -> ValidityCore {
    match validity {
        crate::core::typestate::Validity::Valid => ValidityCore::Valid,
        crate::core::typestate::Validity::Invalid => ValidityCore::Invalid,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn id(label: &[u8]) -> FactId {
        fact_id(label)
    }

    fn projected(root: FactId, ids: Vec<FactId>) -> ProjectedLink {
        ProjectedLink {
            complete: true,
            root,
            depth: ids.len().saturating_sub(1) as u64,
            length: ids.len() as u64,
            ids,
        }
    }

    #[test]
    fn link_from_params_preserves_only_link_body_parameters() {
        let parent = id(b"parent");
        let root = id(b"root");

        let link = link_from_params(42, Some(parent), Some(root), "label");

        assert_eq!(link.content, fixed_link_content(42, "label"));
        assert_eq!(&link.content[0..8], &42_u64.to_le_bytes());
        assert_eq!(&link.content[8..40], &fact_id(b"label"));
        assert_eq!(link.prev, Some(parent));
        assert_eq!(link.root, Some(root));
    }

    #[test]
    fn apply_update_is_insert_ignore_by_link_id() {
        let owner = id(b"owner");
        let unrelated = id(b"unrelated");
        let owner_link = Link {
            content: fixed_link_content(0, "owner"),
            prev: None,
            root: None,
        };
        let unrelated_link = Link {
            content: fixed_link_content(0, "unrelated"),
            prev: None,
            root: None,
        };
        let first_projected = projected(owner, vec![owner]);
        let unrelated_projected = incomplete_projected_link(unrelated, &unrelated_link);
        let mut state = LinkState::default();

        <LinkProjector as Projector>::apply_update(
            &mut state,
            LinkUpdate {
                id: unrelated,
                link: unrelated_link,
                validity: Validity::Invalid,
            },
        );
        <LinkProjector as Projector>::apply_update(
            &mut state,
            LinkUpdate {
                id: owner,
                link: owner_link.clone(),
                validity: Validity::Valid,
            },
        );
        <LinkProjector as Projector>::apply_update(
            &mut state,
            LinkUpdate {
                id: owner,
                link: owner_link,
                validity: Validity::Invalid,
            },
        );

        assert_eq!(state.seen.get(&unrelated), Some(&Validity::Invalid));
        assert_eq!(state.projected.get(&unrelated), Some(&unrelated_projected));
        assert_eq!(state.seen.get(&owner), Some(&Validity::Valid));
        assert_eq!(state.projected.get(&owner), Some(&first_projected));
        assert_eq!(state.seen.len(), 2);
        assert_eq!(state.projected.len(), 2);
    }
}

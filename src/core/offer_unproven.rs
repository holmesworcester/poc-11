//! Needs/offers edges — `extract` emits `Offer<Asserted>` (syntactic,
//! content-pure, possibly from a forged or not-yet-valid fact); the index
//! persists that dirty layer. [`Offer::validate`] is the ONLY bridge to
//! [`ValidatedOffer`], the clean evidence that populates a
//! [`crate::core::typestate::Context`]. A validated offer carries the offering
//! fact id, because owner identity is part of the evidence a projector must be
//! able to check. A `kind` field exists only on asserted edges; validated context
//! entries have no direction bit, because only offers can be promoted (a need is
//! a lookup key, never "validated"). Edges are *valueless* (§6): matching is on
//! the key, and any value is read from the fact body at project time.
//!
//! Invariant checklist (Verus):
//! Owned invariant: edge representation and promotion shape.
//! - [ ] Safety: asserted needs/offers are routing claims, not proof that their
//!       owner is valid or authorized.
//! - [x] Safety: role/key match atoms are exact value comparisons; dependency
//!       discovery cannot smuggle fact body data through these fields. Verified
//!       below in this file by `match_address_atoms_exact`. The scope-inclusive
//!       `(role, scope, key)` gate is owned by `core::engine`.
//! - [x] Safety: direction checks distinguish needs from offers exactly; engine
//!       promotion can filter by this executable predicate. Verified below in
//!       this file by `edge_kind_direction_exact`.
//! - [x] Safety: only offers, never needs, may be promoted to validated context:
//!       the clean runtime type is `ValidatedOffer`, which has no `Need` variant,
//!       and the engine imports the direction kernel before calling `validate`.
//!       Verified below in this file by `validated_offer_core` and by
//!       `src/core/engine_unproven.rs::promote_valid_offers_for` calling
//!       `Offer<Asserted>::is_offer`.
//! - [x] Safety: promotion preserves the asserted edge's address and metadata,
//!       and attaches the offering fact id as the validated owner.
//!       Verified below in this file.
//! - [ ] Safety: the authority to call promotion belongs to `core::engine`.
//! Imported theorem checklist:
//! - [x] No imported theorem required for representation shape; local proofs are
//!       `src/core/offer_unproven.rs::asserted_edge_address_shape`,
//!       `src/core/offer_unproven.rs::validate_preserves_offer_address`, and
//!       `src/core/offer_unproven.rs::validated_offer_typestate_only`,
//!       `src/core/offer_unproven.rs::validated_offer_core`,
//!       `src/core/offer_unproven.rs::edge_kind_direction_exact`, and
//!       `src/core/offer_unproven.rs::match_address_atoms_exact`.
//! - [x] `core::engine`: Verus-visible promotion authority for
//!       `Offer<Asserted>::validate`. Proven in
//!       `src/core/engine_unproven.rs::engine_promotes_only_valid_owner_offers`.
//! Proof strategy:
//! - Prove `Offer<Asserted>` constructors set only the requested direction and
//!   match address with fixed default scope/polarity/binding.
//! - Prove `Offer<Asserted>::validate` copies every semantic field unchanged and
//!   returns a concrete owner-bearing `ValidatedOffer`.
//! - Keep `validate` visible only inside `core` so the engine remains the single
//!   promotion authority.
use std::marker::PhantomData;

use super::item::FactId;
use super::typestate::Asserted;
use vstd::prelude::*;

verus! {

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EdgeKindCore {
    Need,
    Offer,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScopeCore {
    Local,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PolarityCore {
    Additive,
    Suppressing,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindingCore {
    Forward,
    LateBound,
}

/// The match namespace (poc-10's "role"). The toy uses one:
/// [`crate::facts::link::LINK`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Role(pub u64);

/// Match scope. The toy is single-scope; real families add workspace/etc.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Scope {
    Local,
}

/// A concrete match address. For links it is a [`super::item::FactId`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Key(pub [u8; 32]);

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum EdgeKind {
    Need,
    Offer,
}

/// Additive (toy) vs suppressing (tombstones — Stage 2). The marker rides on the
/// edge so the projector *proves* it, rather than a registration flag (§5).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Polarity {
    Additive,
    Suppressing,
}

/// Forward / closure-carried (toy) vs late-binding / reverse-keyed (Stage 2).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Binding {
    Forward,
    LateBound,
}

/// A clean context offer. Unlike asserted edges, this has no direction bit:
/// validated context entries are always offers, and they always name the valid
/// fact that produced them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ValidatedOffer {
    pub owner: [u8; 32],
    pub role: Role,
    pub scope: Scope,
    pub key: Key,
    pub polarity: Polarity,
    pub binding: Binding,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EdgeShapeCore {
    pub kind: EdgeKindCore,
    pub scope: ScopeCore,
    pub polarity: PolarityCore,
    pub binding: BindingCore,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EdgeLayerCore {
    Asserted,
    Validated,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TypedEdgeCore {
    pub layer: EdgeLayerCore,
    pub shape: EdgeShapeCore,
}

pub closed spec fn asserted_edge_shape_spec(kind: EdgeKindCore) -> EdgeShapeCore {
    EdgeShapeCore {
        kind,
        scope: ScopeCore::Local,
        polarity: PolarityCore::Additive,
        binding: BindingCore::Forward,
    }
}

pub closed spec fn validate_shape_spec(shape: EdgeShapeCore) -> EdgeShapeCore {
    shape
}

pub closed spec fn asserted_edge_spec(kind: EdgeKindCore) -> TypedEdgeCore {
    TypedEdgeCore {
        layer: EdgeLayerCore::Asserted,
        shape: asserted_edge_shape_spec(kind),
    }
}

pub closed spec fn validate_edge_spec(edge: TypedEdgeCore) -> TypedEdgeCore {
    TypedEdgeCore {
        layer: EdgeLayerCore::Validated,
        shape: validate_shape_spec(edge.shape),
    }
}

pub closed spec fn role_eq(left: Role, right: Role) -> bool {
    left.0 == right.0
}

pub closed spec fn scope_eq(left: Scope, right: Scope) -> bool {
    match (left, right) {
        (Scope::Local, Scope::Local) => true,
    }
}

pub closed spec fn key_eq(left: Key, right: Key) -> bool {
    left.0[0] == right.0[0] && left.0[1] == right.0[1] && left.0[2] == right.0[2]
        && left.0[3] == right.0[3] && left.0[4] == right.0[4]
        && left.0[5] == right.0[5] && left.0[6] == right.0[6]
        && left.0[7] == right.0[7] && left.0[8] == right.0[8]
        && left.0[9] == right.0[9] && left.0[10] == right.0[10]
        && left.0[11] == right.0[11] && left.0[12] == right.0[12]
        && left.0[13] == right.0[13] && left.0[14] == right.0[14]
        && left.0[15] == right.0[15] && left.0[16] == right.0[16]
        && left.0[17] == right.0[17] && left.0[18] == right.0[18]
        && left.0[19] == right.0[19] && left.0[20] == right.0[20]
        && left.0[21] == right.0[21] && left.0[22] == right.0[22]
        && left.0[23] == right.0[23] && left.0[24] == right.0[24]
        && left.0[25] == right.0[25] && left.0[26] == right.0[26]
        && left.0[27] == right.0[27] && left.0[28] == right.0[28]
        && left.0[29] == right.0[29] && left.0[30] == right.0[30]
        && left.0[31] == right.0[31]
}

pub closed spec fn edge_kind_is_need(kind: EdgeKind) -> bool {
    match kind {
        EdgeKind::Need => true,
        EdgeKind::Offer => false,
    }
}

pub closed spec fn edge_kind_is_offer(kind: EdgeKind) -> bool {
    match kind {
        EdgeKind::Need => false,
        EdgeKind::Offer => true,
    }
}

pub fn asserted_edge_shape_core(kind: EdgeKindCore) -> (shape: EdgeShapeCore)
    ensures
        shape == asserted_edge_shape_spec(kind),
        shape.kind == kind,
        shape.scope == ScopeCore::Local,
        shape.polarity == PolarityCore::Additive,
        shape.binding == BindingCore::Forward,
{
    EdgeShapeCore {
        kind,
        scope: ScopeCore::Local,
        polarity: PolarityCore::Additive,
        binding: BindingCore::Forward,
    }
}

pub fn validate_shape_core(shape: EdgeShapeCore) -> (validated: EdgeShapeCore)
    ensures
        validated == validate_shape_spec(shape),
        validated.kind == shape.kind,
        validated.scope == shape.scope,
        validated.polarity == shape.polarity,
        validated.binding == shape.binding,
{
    shape
}

pub fn asserted_edge_core(kind: EdgeKindCore) -> (edge: TypedEdgeCore)
    ensures
        edge == asserted_edge_spec(kind),
        edge.layer == EdgeLayerCore::Asserted,
        edge.shape.kind == kind,
        edge.shape.scope == ScopeCore::Local,
        edge.shape.polarity == PolarityCore::Additive,
        edge.shape.binding == BindingCore::Forward,
{
    TypedEdgeCore {
        layer: EdgeLayerCore::Asserted,
        shape: asserted_edge_shape_core(kind),
    }
}

pub fn validate_edge_core(edge: TypedEdgeCore) -> (validated: TypedEdgeCore)
    requires
        edge.layer == EdgeLayerCore::Asserted,
    ensures
        validated == validate_edge_spec(edge),
        validated.layer == EdgeLayerCore::Validated,
        validated.shape.kind == edge.shape.kind,
        validated.shape.scope == edge.shape.scope,
        validated.shape.polarity == edge.shape.polarity,
        validated.shape.binding == edge.shape.binding,
{
    TypedEdgeCore {
        layer: EdgeLayerCore::Validated,
        shape: validate_shape_core(edge.shape),
    }
}

pub closed spec fn validated_offer_spec(
    owner: [u8; 32],
    role: Role,
    scope: Scope,
    key: Key,
    polarity: Polarity,
    binding: Binding,
) -> ValidatedOffer {
    ValidatedOffer {
        owner,
        role,
        scope,
        key,
        polarity,
        binding,
    }
}

pub fn validated_offer_core(
    owner: [u8; 32],
    role: Role,
    scope: Scope,
    key: Key,
    polarity: Polarity,
    binding: Binding,
) -> (offer: ValidatedOffer)
    ensures
        offer == validated_offer_spec(owner, role, scope, key, polarity, binding),
        offer.owner == owner,
        offer.role == role,
        offer.scope == scope,
        offer.key == key,
        offer.polarity == polarity,
        offer.binding == binding,
{
    ValidatedOffer {
        owner,
        role,
        scope,
        key,
        polarity,
        binding,
    }
}

pub fn edge_kind_is_need_core(kind: EdgeKind) -> (is_need: bool)
    ensures
        is_need == edge_kind_is_need(kind),
{
    match kind {
        EdgeKind::Need => true,
        EdgeKind::Offer => false,
    }
}

pub fn edge_kind_is_offer_core(kind: EdgeKind) -> (is_offer: bool)
    ensures
        is_offer == edge_kind_is_offer(kind),
{
    match kind {
        EdgeKind::Need => false,
        EdgeKind::Offer => true,
    }
}

pub fn role_eq_core(left: Role, right: Role) -> (equal: bool)
    ensures
        equal == role_eq(left, right),
{
    left.0 == right.0
}

pub fn scope_eq_core(left: Scope, right: Scope) -> (equal: bool)
    ensures
        equal == scope_eq(left, right),
{
    match (left, right) {
        (Scope::Local, Scope::Local) => true,
    }
}

pub fn key_eq_core(left: Key, right: Key) -> (equal: bool)
    ensures
        equal == key_eq(left, right),
{
    left.0[0] == right.0[0] && left.0[1] == right.0[1] && left.0[2] == right.0[2]
        && left.0[3] == right.0[3] && left.0[4] == right.0[4]
        && left.0[5] == right.0[5] && left.0[6] == right.0[6]
        && left.0[7] == right.0[7] && left.0[8] == right.0[8]
        && left.0[9] == right.0[9] && left.0[10] == right.0[10]
        && left.0[11] == right.0[11] && left.0[12] == right.0[12]
        && left.0[13] == right.0[13] && left.0[14] == right.0[14]
        && left.0[15] == right.0[15] && left.0[16] == right.0[16]
        && left.0[17] == right.0[17] && left.0[18] == right.0[18]
        && left.0[19] == right.0[19] && left.0[20] == right.0[20]
        && left.0[21] == right.0[21] && left.0[22] == right.0[22]
        && left.0[23] == right.0[23] && left.0[24] == right.0[24]
        && left.0[25] == right.0[25] && left.0[26] == right.0[26]
        && left.0[27] == right.0[27] && left.0[28] == right.0[28]
        && left.0[29] == right.0[29] && left.0[30] == right.0[30]
        && left.0[31] == right.0[31]
}

pub proof fn asserted_edge_address_shape(kind: EdgeKindCore)
    ensures
        asserted_edge_spec(kind).layer == EdgeLayerCore::Asserted,
        asserted_edge_spec(kind).shape.kind == kind,
        asserted_edge_spec(kind).shape.scope == ScopeCore::Local,
        asserted_edge_spec(kind).shape.polarity == PolarityCore::Additive,
        asserted_edge_spec(kind).shape.binding == BindingCore::Forward,
{
}

pub proof fn validate_preserves_offer_address(shape: EdgeShapeCore)
    ensures
        validate_shape_spec(shape).kind == shape.kind,
        validate_shape_spec(shape).scope == shape.scope,
        validate_shape_spec(shape).polarity == shape.polarity,
        validate_shape_spec(shape).binding == shape.binding,
{
}

pub proof fn validated_offer_typestate_only(shape: EdgeShapeCore)
    ensures
        ({
            let edge = TypedEdgeCore {
                layer: EdgeLayerCore::Asserted,
                shape,
            };
            validate_edge_spec(edge).layer == EdgeLayerCore::Validated
                && validate_edge_spec(edge).shape == shape
        }),
{
}

pub proof fn edge_kind_direction_exact(kind: EdgeKind)
    ensures
        edge_kind_is_need(kind) == !edge_kind_is_offer(kind),
{
}

pub proof fn match_address_atoms_exact(left_role: Role, right_role: Role, left_key: Key, right_key: Key)
    ensures
        role_eq(left_role, right_role) == (left_role.0 == right_role.0),
        key_eq(left_key, right_key)
            == (
                left_key.0[0] == right_key.0[0]
                    && left_key.0[1] == right_key.0[1]
                    && left_key.0[2] == right_key.0[2]
                    && left_key.0[3] == right_key.0[3]
                    && left_key.0[4] == right_key.0[4]
                    && left_key.0[5] == right_key.0[5]
                    && left_key.0[6] == right_key.0[6]
                    && left_key.0[7] == right_key.0[7]
                    && left_key.0[8] == right_key.0[8]
                    && left_key.0[9] == right_key.0[9]
                    && left_key.0[10] == right_key.0[10]
                    && left_key.0[11] == right_key.0[11]
                    && left_key.0[12] == right_key.0[12]
                    && left_key.0[13] == right_key.0[13]
                    && left_key.0[14] == right_key.0[14]
                    && left_key.0[15] == right_key.0[15]
                    && left_key.0[16] == right_key.0[16]
                    && left_key.0[17] == right_key.0[17]
                    && left_key.0[18] == right_key.0[18]
                    && left_key.0[19] == right_key.0[19]
                    && left_key.0[20] == right_key.0[20]
                    && left_key.0[21] == right_key.0[21]
                    && left_key.0[22] == right_key.0[22]
                    && left_key.0[23] == right_key.0[23]
                    && left_key.0[24] == right_key.0[24]
                    && left_key.0[25] == right_key.0[25]
                    && left_key.0[26] == right_key.0[26]
                    && left_key.0[27] == right_key.0[27]
                    && left_key.0[28] == right_key.0[28]
                    && left_key.0[29] == right_key.0[29]
                    && left_key.0[30] == right_key.0[30]
                    && left_key.0[31] == right_key.0[31]
            ),
{
}

pub proof fn scope_eq_reflexive(scope: Scope)
    ensures
        scope_eq(scope, scope),
{
}

pub proof fn scope_eq_transitive(left: Scope, mid: Scope, right: Scope)
    requires
        scope_eq(left, mid),
        scope_eq(mid, right),
    ensures
        scope_eq(left, right),
{
}

} // verus!

fn edge_kind_to_core(kind: EdgeKind) -> EdgeKindCore {
    match kind {
        EdgeKind::Need => EdgeKindCore::Need,
        EdgeKind::Offer => EdgeKindCore::Offer,
    }
}

fn core_to_edge_kind(kind: EdgeKindCore) -> EdgeKind {
    match kind {
        EdgeKindCore::Need => EdgeKind::Need,
        EdgeKindCore::Offer => EdgeKind::Offer,
    }
}

fn scope_to_core(scope: Scope) -> ScopeCore {
    match scope {
        Scope::Local => ScopeCore::Local,
    }
}

fn core_to_scope(scope: ScopeCore) -> Scope {
    match scope {
        ScopeCore::Local => Scope::Local,
    }
}

fn polarity_to_core(polarity: Polarity) -> PolarityCore {
    match polarity {
        Polarity::Additive => PolarityCore::Additive,
        Polarity::Suppressing => PolarityCore::Suppressing,
    }
}

fn core_to_polarity(polarity: PolarityCore) -> Polarity {
    match polarity {
        PolarityCore::Additive => Polarity::Additive,
        PolarityCore::Suppressing => Polarity::Suppressing,
    }
}

fn binding_to_core(binding: Binding) -> BindingCore {
    match binding {
        Binding::Forward => BindingCore::Forward,
        Binding::LateBound => BindingCore::LateBound,
    }
}

fn core_to_binding(binding: BindingCore) -> Binding {
    match binding {
        BindingCore::Forward => Binding::Forward,
        BindingCore::LateBound => Binding::LateBound,
    }
}

fn edge_shape_to_core<V>(edge: &Offer<V>) -> EdgeShapeCore {
    EdgeShapeCore {
        kind: edge_kind_to_core(edge.kind),
        scope: scope_to_core(edge.scope),
        polarity: polarity_to_core(edge.polarity),
        binding: binding_to_core(edge.binding),
    }
}

impl Scope {
    pub fn as_str(self) -> &'static str {
        match self {
            Scope::Local => "local",
        }
    }
}

/// One needs/offers edge, parameterized by validity. The toy emits only
/// Additive/Forward edges; the other variants exist so the schema and signatures
/// already fit the real model.
#[derive(Clone, Copy)]
pub struct Offer<V> {
    pub kind: EdgeKind,
    pub role: Role,
    pub scope: Scope,
    pub key: Key,
    pub polarity: Polarity,
    pub binding: Binding,
    _v: PhantomData<V>,
}

// `offer`/`need` are the two edge constructors (distinguished by `kind`); `Offer`
// is really an edge carrying both, so the self-named-constructor lint misfires here.
#[allow(clippy::self_named_constructors)]
impl Offer<Asserted> {
    /// An additive, forward OFFER on `key` (a fact's own id, for a self-offer).
    pub fn offer(role: Role, key: Key) -> Self {
        Self::edge(EdgeKind::Offer, role, key)
    }

    /// An additive, forward NEED on `key`.
    pub fn need(role: Role, key: Key) -> Self {
        Self::edge(EdgeKind::Need, role, key)
    }

    fn edge(kind: EdgeKind, role: Role, key: Key) -> Self {
        let shape = asserted_edge_core(edge_kind_to_core(kind)).shape;
        Self {
            kind: core_to_edge_kind(shape.kind),
            role,
            scope: core_to_scope(shape.scope),
            key,
            polarity: core_to_polarity(shape.polarity),
            binding: core_to_binding(shape.binding),
            _v: PhantomData,
        }
    }

    /// The ONLY bridge to the clean layer. The caller must have validated the
    /// owning item (its `project` returned `Valid`); Stage 1 turns that
    /// precondition into a Verus `requires`. The owner id is attached here so
    /// projectors can check which valid fact produced the context evidence.
    pub(in crate::core) fn validate(self, owner: FactId) -> ValidatedOffer {
        let shape = validate_edge_core(TypedEdgeCore {
            layer: EdgeLayerCore::Asserted,
            shape: edge_shape_to_core(&self),
        })
        .shape;
        validated_offer_core(
            owner,
            self.role,
            core_to_scope(shape.scope),
            self.key,
            core_to_polarity(shape.polarity),
            core_to_binding(shape.binding),
        )
    }
}

impl<V> Offer<V> {
    pub fn is_need(&self) -> bool {
        edge_kind_is_need_core(self.kind)
    }
    pub fn is_offer(&self) -> bool {
        edge_kind_is_offer_core(self.kind)
    }
}

impl ValidatedOffer {
    /// The fact id whose successful projection produced this validated offer.
    pub fn owner(&self) -> FactId {
        self.owner
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEST_ROLE: Role = Role(100);

    fn key(byte: u8) -> Key {
        Key([byte; 32])
    }

    fn assert_fixed_asserted_shape(edge: &Offer<Asserted>, kind: EdgeKind, key: Key) {
        assert_eq!(edge.kind, kind);
        assert_eq!(edge.role, TEST_ROLE);
        assert_eq!(edge.scope, Scope::Local);
        assert_eq!(edge.key, key);
        assert_eq!(edge.polarity, Polarity::Additive);
        assert_eq!(edge.binding, Binding::Forward);
    }

    #[test]
    fn asserted_offer_and_need_constructors_set_only_direction_and_address() {
        let offer_key = key(7);
        let need_key = key(9);

        let offer = Offer::offer(TEST_ROLE, offer_key);
        let need = Offer::need(TEST_ROLE, need_key);

        assert_fixed_asserted_shape(&offer, EdgeKind::Offer, offer_key);
        assert!(offer.is_offer());
        assert!(!offer.is_need());

        assert_fixed_asserted_shape(&need, EdgeKind::Need, need_key);
        assert!(need.is_need());
        assert!(!need.is_offer());
    }

    #[test]
    fn validation_preserves_runtime_address_and_edge_metadata() {
        let asserted = Offer::offer(TEST_ROLE, key(11));
        let owner = key(13).0;
        let validated = asserted.validate(owner);

        assert_eq!(validated.owner(), owner);
        assert_eq!(validated.role, asserted.role);
        assert_eq!(validated.scope, asserted.scope);
        assert_eq!(validated.key, asserted.key);
        assert_eq!(validated.polarity, asserted.polarity);
        assert_eq!(validated.binding, asserted.binding);
    }
}

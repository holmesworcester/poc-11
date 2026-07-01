use std::fs;
use std::path::Path;
use std::process::Command;

fn source_text(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|err| panic!("read {}: {err}", path.display()))
}

fn normalize_whitespace(text: &str) -> String {
    text.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn uncommented_source(text: &str) -> String {
    text.lines()
        .filter(|line| {
            let trimmed = line.trim_start();
            !trimmed.starts_with("//")
        })
        .collect::<Vec<_>>()
        .join("\n")
}

fn doc_section(text: &str, heading: &str) -> String {
    let mut out = Vec::new();
    let mut in_section = false;
    for line in text.lines() {
        let trimmed = line.trim_start();
        let Some(rest) = trimmed.strip_prefix("//!") else {
            if in_section {
                break;
            }
            continue;
        };
        let body = rest.trim_start();
        if body == heading {
            in_section = true;
            continue;
        }
        if in_section
            && body.ends_with(':')
            && !body.starts_with("- ")
            && body.chars().next().is_some_and(|c| c.is_ascii_uppercase())
        {
            break;
        }
        if in_section {
            out.push(body.to_string());
        }
    }
    out.join("\n")
}

fn doc_between(text: &str, start: &str, end: &str) -> String {
    let start_idx = text
        .find(start)
        .unwrap_or_else(|| panic!("missing section start {start:?}"));
    let rest = &text[start_idx..];
    let end_idx = rest
        .find(end)
        .unwrap_or_else(|| panic!("missing section end {end:?} after {start:?}"));
    rest[..end_idx].to_string()
}

fn rust_symbol_exists(text: &str, symbol: &str) -> bool {
    [
        format!("pub proof fn {symbol}"),
        format!("proof fn {symbol}"),
        format!("pub fn {symbol}"),
        format!("fn {symbol}"),
        format!("pub closed spec fn {symbol}"),
        format!("closed spec fn {symbol}"),
    ]
    .iter()
    .any(|needle| text.contains(needle))
}

fn collect_rs_files(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
    for entry in fs::read_dir(dir).unwrap_or_else(|err| panic!("read dir {}: {err}", dir.display()))
    {
        let entry =
            entry.unwrap_or_else(|err| panic!("read dir entry in {}: {err}", dir.display()));
        let path = entry.path();
        if path.is_dir() {
            collect_rs_files(&path, out);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            out.push(path);
        }
    }
}

#[test]
fn verus_proofs_do_not_use_escape_hatches() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    collect_rs_files(&root.join("src"), &mut files);

    for path in files {
        let text = uncommented_source(&source_text(&path));
        for forbidden in [
            "assume(",
            "assume (",
            "admit();",
            "admit ();",
            "external_body",
            "axiom",
        ] {
            assert!(
                !text.contains(forbidden),
                "{} contains forbidden Verus proof escape hatch {forbidden:?}",
                path.strip_prefix(root).unwrap_or(&path).display()
            );
        }
    }
}

#[test]
fn verus_specs_are_not_public_open_by_default() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = Vec::new();
    collect_rs_files(&root.join("src"), &mut files);

    for path in files {
        let text = uncommented_source(&source_text(&path));
        assert!(
            !text.contains("pub open spec fn"),
            "{} contains public open spec function; keep specs private/open or public/closed unless review justifies abstraction leakage",
            path.strip_prefix(root).unwrap_or(&path).display()
        );
    }
}

#[test]
fn in_memory_projection_note_records_extract_project_boundary() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let note = source_text(&root.join("docs/research/in-memory-projection-bounded-replay.md"));
    let normalized = normalize_whitespace(&note);

    for required in [
        "persist facts and a syntactic needs/offers index; project the active range in memory; resolve cross-time matches by lookup",
        "fn extract(item: &Item) -> Vec<Edge>",
        "fn project(",
        "fn project(item: &Admitted<Self::Item>, ctx: Context<Validated>)",
        ") -> ProjectOutcome<Self::Update>",
        "fn update_owner(update: &Self::Update) -> FactId",
        "fn apply_update(st: &mut Self::State, update: Self::Update)",
        "`extract` is context-free by signature",
        "The closure rule: addresses must be self-contained",
        "every context address a fact will ever need must be carried in — or derivable from — that fact's own fields",
        "Those copied addresses are asserted routing hints, not authority",
        "`project` must compare them with validated parent/context facts before materializing state or effects",
        "A forged child can dirty the syntactic index with useless edges, but it cannot create validated state",
        "The index is the `Asserted` (dirty) layer",
        "They promote to **`Validated`** only when `project` validates the item in Pass 2",
        "socket, filesystem, and SQLite wrappers feed bytes through verified decode/admission",
        "errors must not create validated state",
        "relentlessly move as much behavior as possible into Verus-proven executable kernels",
        "the runtime turn itself can be proven",
        "`src/facts/` is proof-targeted",
        "Keep the poc-10 family-directory shape",
        "`src/facts/link/` should own family-local modules such as `api`, `project`, `cli`",
        "`src/helpers/` is the explicit trusted boundary",
        "Files without `_unproven` in `core` or `facts` must have their invariants covered by Verus-verified executable code",
    ] {
        assert!(
            normalized.contains(required),
            "in-memory projection note is missing boundary detail {required:?}"
        );
    }
}

#[test]
fn proof_plan_records_unproven_to_unsuffixed_migration_and_link_domain_theorem() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let plan = source_text(&root.join("docs/proof-plan.md"));
    let normalized = normalize_whitespace(&plan);

    for required in [
        "There is no `_proven` suffix",
        "Most `src/core/*_unproven.rs` files contain the remaining operational core shell",
        "`src/core/typestate.rs` has moved out of `_unproven`",
        "`src/facts/link/project.rs` contains link codec, extraction, and projection together",
        "`src/facts/link/project.rs`: proved link fact-family module for the stylized model",
        "Do not split out a parallel proven copy",
        "The `_unproven` naming rule is repository policy, not a semantic Verus theorem",
        "Enforce it with source-tree tests and review gates",
        "Core proofs are about all possible fact families routed through the engine",
        "executable decode-header acceptance with a fixed content offset",
        "The current runnable toy uses fixed-length fact fields only",
        "content: [u8; 40]",
        "wire = tag[1] | has_prev[1] | prev[32] | has_root[1] | root[32] | content[40]",
        "Absent `prev` and `root` slots are zero-filled and rejected if nonzero",
        "`timestamp_le[8] | label_digest[32]`",
        "exact Verus-visible id-vector construction",
        "Source-file invariant checklists should state user-significant or threat-model-significant properties first",
        "Every checklist item must be labeled `Safety:` or `Liveness:`",
        "Do not put OS/socket/filesystem progress in a Verus invariant",
        "Each invariant has one proof owner",
        "`facts::link::project`",
        "explicit trusted crypto boundary for content-addressed canonical bytes",
        "Generic fact-family interface confinement",
        "each fact family owns its concrete canonical codec",
        "In the current root/domain model, a root link (`prev=None, root=None`) is valid as `valid_link(self_id, self_id)`",
        "A child link is valid only when validated context contains `valid_link(parent_id, claimed_root_id)`",
        "Malformed `prev`/`root` combinations emit no edges and cannot validate",
        "The link projector proves any valid projection statement is for its own fact id and semantic root",
        "imports the core engine theorem that every Verus-visible validated offer has a valid owner",
        "It also imports the concrete runtime bridge",
        "`core::engine` checks the Vec-backed validated-offer/dependency invariant",
        "derivable-chain transitive validity over decoded link facts",
        "The stronger link-owned theorem runs over explicit decoded-link inputs",
        "link derivable through its own `prev/root` fields",
        "The engine runtime has been simplified to Vec-backed state",
        "running transitions directly",
        "before any HashMap/view optimization",
        "Runtime id queue scheduling now calls a Verus-verified Vec-backed enqueue kernel",
        "The projection path now also calls Verus-verified kernels for validated-context gating",
        "Admission now runs through a single `AdmissionPlan`",
        "Turn dispatch and effect-result dispatch now run through concrete",
        "Bounded drain now reports whether it reached idle",
        "checks the Vec-backed engine invariant before replay reports results",
        "remaining core proof work is completeness/liveness",
        "replay completeness showing concrete replay discovers the decoded links",
        "The target composition theorem is",
        "core drain-prefix validated-context provenance",
        "core replay dependency-closure soundness",
        "link's parent/root projection contract",
        "Multiple anchors are allowed; the starter model does not prove global root uniqueness",
        "valid_link(link_id, root_id)",
        "no cross-root splice validates",
        "Fair-input liveness model",
        "A file loses `_unproven` only after its invariant-bearing behavior is covered by Verus-verified executable code",
        "statement-to-owner lemma",
        "The current link proof proves the induction over explicit decoded-link inputs and `prev/root` dependencies",
    ] {
        assert!(
            normalized.contains(required),
            "proof plan is missing migration detail {required:?}"
        );
    }

    for stale in [
        "types_proven.rs",
        "turn_proven.rs",
        "project_proven.rs",
        "author_proven.rs",
        "composition wrappers are proved",
        "That file has not completed its unsuffixed migration",
        "end-to-end core/replay graph composition is still open",
        "runtime_engine_refines_transition_trace",
        "project_unproven",
    ] {
        assert!(
            !normalized.contains(stale),
            "proof plan should use unsuffixed proven files instead of stale target {stale:?}"
        );
    }
}

#[test]
fn proof_projector_style_guide_records_narrative_structure() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let guide = source_text(&root.join("docs/proof-projector-style.md"));
    let normalized = normalize_whitespace(&guide);

    for required in [
        "Write projector proof files as a story",
        "Bytes establish identity",
        "Shape determines which semantic path applies",
        "Extraction declares exactly what the fact may later claim and need",
        "Validated context supplies authority",
        "Projection promotes only the statement justified by that authority",
        "Projector state records only owned read-model consequences",
        "Composition imports core/replay provenance",
        "A numbered top-of-file policy",
        "The opening proof checklist, kept near the top of the file",
        "The imported proof checklist, kept with explicit owner file and theorem names",
        "The proof strategy section, kept as the local argument for this file",
        "The checklist sections are part of the narrative",
        "Do not replace them with section headings or prose-only policy",
        "Invariant checklist (Verus):",
        "Imported theorem checklist:",
        "Local theorem checklist:",
        "Proof strategy:",
        "Completion plan for unchecked items:",
        "Do not omit the opening proof checklist, imported proof checklist, or proof strategy section",
        "Runtime types near the top",
        "Proof vocabulary after runtime types",
        "each primary runtime function is followed by its proof handlers",
        "Do not group all Verus specs first and all runtime code last",
        "Use named phase headers and named subsections",
        "Do not use numeric section comments as the hierarchy",
        "=== Vocabulary ===",
        "Role: define the nouns before making claims",
        "=== Spec Models ===",
        "Role: define intended meaning",
        "=== Executable Kernels ===",
        "Role: implement the spec models as verified running Verus-visible functions",
        "=== Lemmas ===",
        "Role: package reusable theorem facts over the kernels",
        "=== Runtime Implementation ===",
        "Role: route real Rust behavior through verified kernels",
        "=== Wiring And Boundary ===",
        "Role: connect the fact-family implementation to the generic Projector trait",
        "POLICY. A link is valid iff",
        "CODEC. Its bytes decode canonically",
        "SHAPE. It is either a root, a child, or malformed",
        "EXTRACT. Roots assert `valid_link(self,self)`",
        "CONTEXT. A child may validate only from exact owner-sensitive parent/root",
        "PROJECT. A valid projection promotes only its own statement and emits",
        "no raw facts",
        "STATE. Projection updates only this link id's read-model entry",
        "COMPOSE. The local child step composes with core/replay provenance",
        "Primary Functions And Handlers",
        "Avoid this shape",
        "All specs All executable kernels All proof lemmas All runtime functions",
        "Branch Paths",
        "Root path",
        "Child path",
        "Malformed path",
        "Complete report path",
        "Incomplete report path",
        "A link fact is authority for at most one statement",
        "The codec binds self_id to canonical bytes",
        "Core/replay proofs are responsible",
        "fact declares a domain id",
        "projector requires validated context for that dependency",
        "projector emits validated statements only inside that same domain",
        "New or reorganized proof projector work should include realistic tests",
        "Canonical codec round-trips accepted bytes and ids",
        "Updates are insert/ignore by owner id",
        "Complete reports derive only from complete same-root parent reports",
        "Commit the completed work on that same worktree branch before handoff or review",
    ] {
        assert!(
            normalized.contains(required),
            "proof projector style guide is missing required narrative detail {required:?}"
        );
    }

    let plan = source_text(&root.join("docs/proof-plan.md"));
    assert!(
        plan.contains("docs/proof-projector-style.md"),
        "proof plan should point fact-family projector authors at the style guide"
    );
}

#[test]
fn link_project_file_follows_proof_projector_narrative_sections() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let project = source_text(&root.join("src/facts/link/project.rs"));
    let normalized = normalize_whitespace(&project);

    for required in [
        "POLICY. A link is valid iff",
        "1. CODEC. Its bytes decode canonically to exactly one `Link`",
        "2. SHAPE. It is either a root, a child, or malformed",
        "3. EXTRACT. Roots assert `valid_link(self,self)`",
        "4. CONTEXT. A child may validate only from exact owner-sensitive parent/root",
        "5. PROJECT. A valid projection promotes only its own statement and emits no",
        "raw facts",
        "6. STATE. Projection updates only this link id's read-model entry",
        "7. COMPOSE. The local child step composes with core/replay provenance",
        "Invariant checklist (Verus):",
        "Imported theorem checklist:",
        "Local theorem checklist:",
        "Proof strategy:",
        "Reader map:",
        "Vocabulary defines the runtime and Verus-visible nouns",
        "Spec models define intended meaning",
        "Executable kernels prove running Verus-visible implementations",
        "Lemmas expose reusable theorem facts",
        "Runtime implementation routes real Rust behavior through the kernels",
        "Wiring and boundary code connects link semantics to the generic projector",
        "=== Vocabulary ===",
        "Runtime Surface.",
        "Proof Vocabulary.",
        "Shape Predicates And Statement Helpers.",
        "=== Spec Models ===",
        "Projection Validity Model.",
        "This is the central validity rule for the link family",
        "Extraction Model.",
        "Extraction is the fact's declaration of what it may later claim",
        "Canonical Codec Model.",
        "The codec model fixes the byte-level identity of a link",
        "`tag | has_prev | prev[32] | has_root | root[32] | content[40]`",
        "fixed id slots",
        "fixed content",
        "Composition Model.",
        "Local projection proves one link step at a time",
        "and, when the core",
        "dependency graph is available",
        "consumer/provider edges",
        "decoded-world/fuel model for recursively following `prev`",
        "Projected Report Model.",
        "Projected reports are read-model state, not validity evidence",
        "=== Executable Kernels ===",
        "Codec Kernels.",
        "These executable helpers implement the canonical byte model",
        "Projected Report Kernel.",
        "This executable kernel implements the report model",
        "used by runtime read-model",
        "Projection Validity Kernel.",
        "This kernel is the main proof target for user-visible validity behavior",
        "=== Lemmas ===",
        "Projection Lemmas.",
        "Composition Lemmas.",
        "recorded-dependency",
        "lemmas then import core provenance",
        "transitive validity facts",
        "Projected Report Lemmas.",
        "=== Runtime Implementation ===",
        "Runtime Construction.",
        "Runtime Canonical Codec.",
        "Runtime Extraction.",
        "Runtime Projection Validity.",
        "Runtime Output And Read Model.",
        "This is where projection consequences become `LinkState` entries",
        "=== Wiring And Boundary ===",
        "Projector Trait Wiring.",
        "These methods are the engine-facing boundary for link semantics",
        "Runtime Bridge Helpers.",
    ] {
        assert!(
            normalized.contains(required),
            "link project file is missing proof-projector narrative section {required:?}"
        );
    }

    let vocabulary = project
        .find("// === Vocabulary ===")
        .expect("vocabulary phase");
    let spec_models = project
        .find("// === Spec Models ===")
        .expect("spec models phase");
    let executable_kernels = project
        .find("// === Executable Kernels ===")
        .expect("executable kernels phase");
    let lemmas = project.find("// === Lemmas ===").expect("lemmas phase");
    let runtime_impl = project
        .find("// === Runtime Implementation ===")
        .expect("runtime implementation phase");
    let boundary = project
        .find("// === Wiring And Boundary ===")
        .expect("wiring and boundary phase");
    let runtime_surface = project
        .find("// Runtime Surface.")
        .expect("runtime surface section");
    let proof_vocabulary = project
        .find("// Proof Vocabulary.")
        .expect("proof vocabulary section");
    let runtime_construction = project
        .find("// Runtime Construction.")
        .expect("runtime construction section");
    let bridge = project
        .find("// Runtime Bridge Helpers.")
        .expect("runtime bridge section");
    assert!(
        vocabulary < spec_models
            && spec_models < executable_kernels
            && executable_kernels < lemmas
            && lemmas < runtime_impl
            && runtime_impl < boundary
            && vocabulary < runtime_surface
            && runtime_surface < proof_vocabulary
            && proof_vocabulary < runtime_construction
            && runtime_construction < bridge,
        "link project sections should read as vocabulary, models, kernels, lemmas, runtime, boundary"
    );

    let numeric_section_comments: Vec<&str> = project
        .lines()
        .filter_map(|line| {
            let section = line.trim_start().strip_prefix("// ")?;
            let (number, _) = section.split_once('.')?;
            number.parse::<u32>().ok().map(|_| line.trim())
        })
        .collect();
    assert!(
        numeric_section_comments.is_empty(),
        "link project should use named hierarchical sections, not numeric section comments: {numeric_section_comments:?}"
    );
}

#[test]
fn proof_target_files_have_verus_invariant_checklists() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files = [
        "src/core/admit_unproven.rs",
        "src/core/effects_unproven.rs",
        "src/core/engine_unproven.rs",
        "src/core/index_unproven.rs",
        "src/core/item_unproven.rs",
        "src/core/mod.rs",
        "src/core/offer_unproven.rs",
        "src/core/play_unproven.rs",
        "src/core/projector_unproven.rs",
        "src/core/runtime_unproven.rs",
        "src/core/turn_unproven.rs",
        "src/core/typestate.rs",
        "src/facts/link/api_unproven.rs",
        "src/facts/link/cli_unproven.rs",
        "src/facts/link/mod.rs",
        "src/facts/link/project.rs",
    ];

    for file in files {
        let text = source_text(&root.join(file));
        assert!(
            text.contains("Invariant checklist (Verus):"),
            "{file} is missing its Verus invariant checklist"
        );
        assert!(
            text.contains("Owned invariant:"),
            "{file} must name the invariant owned by that file"
        );
        assert!(
            text.contains("Imported theorem checklist:"),
            "{file} must list imported theorem dependencies as a proven-status checklist"
        );
        assert!(
            text.contains("Proof strategy:"),
            "{file} must describe a local proof strategy"
        );
        let mut in_invariant_checklist = false;
        let mut in_imported_checklist = false;
        let mut imported_items = 0usize;
        for (idx, line) in text.lines().enumerate() {
            let trimmed = line.trim_start();
            if trimmed.contains("Invariant checklist (Verus):") {
                in_invariant_checklist = true;
                in_imported_checklist = false;
                continue;
            }
            if trimmed.contains("Imported theorem checklist:") {
                in_invariant_checklist = false;
                in_imported_checklist = true;
                continue;
            }
            if trimmed.contains("Proof strategy:") {
                in_invariant_checklist = false;
                in_imported_checklist = false;
                continue;
            }
            if in_invariant_checklist && trimmed.starts_with("//! - [ ] ") {
                assert!(
                    trimmed.contains("- [ ] Safety:") || trimmed.contains("- [ ] Liveness:"),
                    "{file}:{} checklist item must be labeled Safety or Liveness",
                    idx + 1
                );
            } else if in_invariant_checklist && trimmed.starts_with("//! - [x] ") {
                assert!(
                    trimmed.contains("- [x] Safety:") || trimmed.contains("- [x] Liveness:"),
                    "{file}:{} checklist item must be labeled Safety or Liveness",
                    idx + 1
                );
            } else if in_imported_checklist && trimmed.starts_with("//! - ") {
                imported_items += 1;
                assert!(
                    trimmed.starts_with("//! - [ ] ") || trimmed.starts_with("//! - [x] "),
                    "{file}:{} imported theorem item must be marked [ ] or [x]",
                    idx + 1
                );
            }
        }
        assert!(
            imported_items > 0,
            "{file} must have at least one imported theorem checklist item"
        );
    }

    let engine = normalize_whitespace(&source_text(&root.join("src/core/engine_unproven.rs")));
    for required in [
        "Owned invariant: validated-context provenance and ongoing engine safety",
        "Safety: every runtime in-memory fact is paired with the id derived from",
        "bytes before the engine hands it to a projector",
        "Safety: the concrete projection path checks readiness and context",
        "collection through the actual Vec-backed validity and validated-offer",
        "runtime_context_offer_allowed_core",
        "Safety: abstract transition helper coverage: every modeled validated",
        "Safety: every abstract admit/query/project/promote/emit transition",
        "Safety: abstract transition helper coverage: raw bytes returned in",
        "Safety: the concrete runtime `EngineState` Vec-backed implementation",
        "Safety: runtime id queue scheduling uses Verus-verified bytewise fact-id",
        "Safety: runtime address matching for readiness checks",
        "runtime_edge_addr_eq_core",
        "Safety: runtime projector state updates are applied only when",
        "runtime_projector_update_owner_gate_core",
        "runtime_enqueue_id_core",
        "runtime_engine_invariant_holds_core",
        "EngineState::runtime_invariant_holds",
        "EngineState::ensure_runtime_invariant",
        "reject any update whose owner is not the",
        "projected fact",
        "Imported theorem checklist:",
        "`core::item`: fact ids identify canonical bytes",
        "`src/core/item_unproven.rs::fact_id_content_address`",
        "`core::offer`: asserted-to-validated promotion preserves edge address",
        "`src/core/offer_unproven.rs::validate_preserves_offer_address`",
        "`src/core/offer_unproven.rs::edge_kind_direction_exact`",
        "`src/core/offer_unproven.rs::match_address_atoms_exact`",
        "`src/core/engine_unproven.rs::engine_transition_preserves_validated_context_provenance`",
        "Proof strategy:",
    ] {
        assert!(
            engine.contains(required),
            "core engine checklist is missing {required:?}"
        );
    }

    let offer = normalize_whitespace(&source_text(&root.join("src/core/offer_unproven.rs")));
    for required in [
        "Owned invariant: edge representation and promotion shape",
        "Safety: role/key match atoms are exact value comparisons",
        "Safety: direction checks distinguish needs from offers exactly",
        "Verified below in this file",
        "Safety: promotion preserves the asserted edge's address and metadata",
        "and attaches the offering fact id as the validated owner",
        "src/core/offer_unproven.rs::asserted_edge_address_shape",
        "src/core/offer_unproven.rs::validate_preserves_offer_address",
        "src/core/offer_unproven.rs::validated_offer_typestate_only",
        "src/core/offer_unproven.rs::edge_kind_direction_exact",
        "src/core/offer_unproven.rs::match_address_atoms_exact",
    ] {
        assert!(
            offer.contains(required),
            "core offer checklist is missing {required:?}"
        );
    }

    let typestate = normalize_whitespace(&source_text(&root.join("src/core/typestate.rs")));
    for required in [
        "Owned invariant: validated context representation",
        "Safety: `Context` can contain only owner-bearing `ValidatedOffer`",
        "Safety: owner-sensitive lookup answers only whether an exact validated",
        "src/core/typestate.rs::context_validated_only",
        "src/core/typestate.rs::context_lookup_exact",
    ] {
        assert!(
            typestate.contains(required),
            "core typestate checklist is missing {required:?}"
        );
    }

    let admit = normalize_whitespace(&source_text(&root.join("src/core/admit_unproven.rs")));
    for required in [
        "Owned invariant: new/local fact admission creates only asserted state",
        "Safety: the admission surface contract constructs no validity",
        "admission_core` and `admission_surface_contract",
        "Safety: concrete `admit` composes `P::encode -> fact_id ->",
        "P::extract -> insert_asserted/flush_fact -> Admitted` exactly",
        "single `AdmissionPlan` for all of those effects",
        "Runtime `admit` passes `AdmissionPlan::edges()` directly to storage",
        "`src/core/item_unproven.rs::fact_id_content_address`",
        "the selected fact family's concrete encoder",
        "Tests with a recording `Index` assert",
        "Imported theorem checklist:",
        "Proof strategy:",
    ] {
        assert!(
            admit.contains(required),
            "core admission checklist is missing model invariant {required:?}"
        );
    }
    for forbidden in [
        "Safety: admission creates an `Admitted` token and asserted storage state",
        "Safety: the admitted token's id/body relation is derived from",
        "extraction exactness is proved by the fact-family projector",
        "admit_establishes_id_body",
    ] {
        assert!(
            !admit.contains(forbidden),
            "core admission checklist must not retain overbroad claim {forbidden:?}"
        );
    }

    let project = source_text(&root.join("src/facts/link/project.rs"));
    let invariant_block = doc_between(
        &project,
        "Invariant checklist (Verus):",
        "Imported theorem checklist:",
    );
    let imported_block = doc_between(
        &project,
        "Imported theorem checklist:",
        "Local theorem checklist:",
    );
    let local_block = doc_between(&project, "Local theorem checklist:", "Proof strategy:");
    for (name, block) in [
        ("link project invariant checklist", invariant_block),
        ("link project local theorem checklist", local_block),
    ] {
        assert!(
            !block.contains("- [ ]"),
            "{name} must be complete before the link-family local proof is treated as proven"
        );
    }
    assert!(
        !imported_block.contains("- [ ]"),
        "link project imported theorem checklist must not keep runtime bridge dependencies open"
    );
    for required_runtime_dependency in [
        "- [x] `core::engine` runtime bridge",
        "runtime_engine_invariant_holds_core",
        "EngineState::ensure_runtime_invariant",
        "- [x] `core::turn` runtime bridge",
        "turn_with_storage",
        "drain_with_status",
        "- [x] `core::play` runtime bridge",
        "Replay::drain",
    ] {
        assert!(
            imported_block.contains(required_runtime_dependency),
            "link project imported theorem checklist must mention checked runtime dependency: {required_runtime_dependency:?}"
        );
    }
    for required_scope in ["`core::engine` model scope", "`core::play` model scope"] {
        assert!(
            imported_block.contains(required_scope),
            "checked link project model import must be scoped explicitly: {required_scope:?}"
        );
    }
    for required_symbol in [
        "link_encode_bytes_core",
        "link_decode_header_core",
        "link_decode_bytes_core",
        "decode_header_accepts_only_canonical_layout",
        "validated_link_offer_statement_to_owner_from_engine",
        "root_link_chain_to_anchor",
        "child_extends_link_chain",
        "replay_preserves_supplied_link_chain_to_anchor",
        "derivable_link_has_transitive_validity",
    ] {
        assert!(
            rust_symbol_exists(&project, required_symbol),
            "link project proof is missing required symbol {required_symbol}"
        );
    }
    for stale in [
        "admit_establishes_id_body",
        "projector_interface_contract",
        "end-to-end composition",
        "every valid child link has a valid same-root parent chain",
        "runtime codec identity",
        "parent_chain_to_anchor",
        "link_chain_composition_core",
        "runtime_engine_refines_transition_trace",
    ] {
        assert!(
            !project.contains(stale),
            "link project should not retain stale or overbroad proof claim {stale:?}"
        );
    }

    let api = normalize_whitespace(&source_text(&root.join("src/facts/link/api_unproven.rs")));
    for required in [
        "Owned invariant: link reporting boundary",
        "Safety: report fields are read from projector-maintained `LinkState`",
        "after replay; this module does not compute them by walking persisted",
        "Safety: missing requested facts return `present=false`",
        "malformed facts",
        "return a replay/decode error before any report can be produced",
        "Safety: `complete` means replay projected the requested head valid",
        "Prove `chain_report` calls replay first",
        "report from `LinkState.projected`",
    ] {
        assert!(
            api.contains(required),
            "link API checklist is missing {required:?}"
        );
    }
}

#[test]
fn core_checklists_mark_open_proof_boundaries_explicitly() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));

    let admit = normalize_whitespace(&source_text(&root.join("src/core/admit_unproven.rs")));
    for required in [
        "- [x] Safety: concrete `admit` composes",
        "single `AdmissionPlan` for all of those effects",
        "Runtime `admit` passes `AdmissionPlan::edges()` directly to storage",
        "`admit` gates `AdmissionPlan::bytes()`",
        "AdmissionPlan::bytes()` with `AdmissionPlan::durable()`",
        "admission_surface_contract",
        "pub fn admission_plan",
        "records_id_computation_step",
        "durable_write_requested",
    ] {
        assert!(
            admit.contains(required),
            "admission checklist should mark closed running-code boundary {required:?}"
        );
    }
    for forbidden in [
        "admit_establishes_id_body",
        "Safety: the admitted token's id/body relation is derived from",
        "extraction exactness is proved by the fact-family projector",
        "current `admission_core` boolean summary does not prove this runtime",
    ] {
        assert!(
            !admit.contains(forbidden),
            "admission checklist should not retain overbroad claim {forbidden:?}"
        );
    }

    let turn = normalize_whitespace(&source_text(&root.join("src/core/turn_unproven.rs")));
    for required in [
        "- [x] Safety: concrete `turn` priority dispatch performs at most one",
        "Runtime `turn` pops at most one `EngineWork`",
        "- [x] Safety: concrete `apply_effect` dispatches helper results only",
        "Runtime `apply_effect` calls `effect_dispatch_core`",
        "missing loads are ignored",
        "- [x] Safety: bounded drain reports whether the worklist reached idle",
        "Runtime `drain_with_status` uses",
        "Preserve the running engine invariant across drains",
        "EngineState::ensure_runtime_invariant",
    ] {
        assert!(
            turn.contains(required),
            "turn checklist should mark closed dispatch boundary {required:?}"
        );
    }
    assert!(
        !turn.contains("helper results enter the engine only through the engine's"),
        "turn checklist should not claim turn_core proves concrete effect dispatch"
    );
    assert!(
        !turn.contains("current `turn_core` boolean summary does not prove that dispatch"),
        "turn checklist should not retain stale dispatch gap"
    );

    let index = normalize_whitespace(&source_text(&root.join("src/core/index_unproven.rs")));
    for required in [
        "not as a proof of SQLite behavior",
        "- [ ] Safety: concrete `SqliteIndex` faithfully implements the abstract",
        "lookup/write contract for fact bytes",
        "sqlite_index_refines_core_index_contract",
    ] {
        assert!(
            index.contains(required),
            "index checklist should mark SQLite refinement as open {required:?}"
        );
    }

    let item = normalize_whitespace(&source_text(&root.join("src/core/item_unproven.rs")));
    for required in [
        "- [ ] Safety: Blake3 is deterministic and collision-resistant",
        "not a Verus theorem for Blake3",
        "explicit trusted crypto assumption",
    ] {
        assert!(
            item.contains(required),
            "item checklist should label crypto as a trust boundary {required:?}"
        );
    }

    let projector =
        normalize_whitespace(&source_text(&root.join("src/core/projector_unproven.rs")));
    for required in [
        "does not prove every implementation's canonical codec",
        "- [x] `core::admit`: projectors receive an `Admitted` token only after the",
        "running `src/core/admit_unproven.rs::AdmissionPlan`",
        "- [x] `core::engine`: projectors receive an `Admitted` token only after the",
        "running admission checks",
    ] {
        assert!(
            projector.contains(required),
            "projector checklist should separate interface confinement from implementation proofs {required:?}"
        );
    }

    let engine = normalize_whitespace(&source_text(&root.join("src/core/engine_unproven.rs")));
    for required in [
        "- [x] Safety: every runtime in-memory fact is paired with the id derived from",
        "storage admission checks `fact_id(bytes) == id`",
        "- [x] Safety: storage lookup results are discovery hints only",
        "query results only through",
        "enqueue helpers",
        "`core::projector`: the generic interface confines projectors",
        "- [ ] Fact-family projector: the selected family supplies its concrete",
        "canonical codec, extraction, durability, projection, and emitted-fact",
        "runtime_engine_invariant_holds_core",
        "EngineState::ensure_runtime_invariant",
    ] {
        assert!(
            engine.contains(required),
            "engine checklist should not import fact-family semantics from core::projector {required:?}"
        );
    }
    assert!(
        !engine.contains("the selected fact family supplies canonical codec"),
        "engine checklist should not overstate the generic projector theorem"
    );

    let cli = normalize_whitespace(&source_text(&root.join("src/facts/link/cli_unproven.rs")));
    assert!(
        cli.contains("- [x] `core::admit`: concrete CLI admission persists exactly"),
        "link CLI checklist should mark concrete admission composition as done"
    );

    let plan = normalize_whitespace(&source_text(&root.join("docs/proof-plan.md")));
    for required in [
        "explicit trusted crypto boundary for content-addressed canonical bytes",
        "Generic fact-family interface confinement",
        "each fact family owns its concrete canonical codec",
    ] {
        assert!(
            plan.contains(required),
            "proof plan ownership table should preserve honest boundary {required:?}"
        );
    }
}

#[test]
fn item_verified_kernel_is_running_code() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let item = source_text(&root.join("src/core/item_unproven.rs"));

    for required in [
        "verus!",
        "pub fn fact_id_contract_core",
        "fact_id_content_address",
        "fact_id_crypto_assumption",
    ] {
        assert!(
            item.contains(required),
            "item file is missing verified-kernel detail {required:?}"
        );
    }

    for required in ["fact_id_contract_core()", "crypto_fact_id(bytes)"] {
        assert!(
            item.contains(required),
            "runtime item code does not delegate to verified-kernel detail {required:?}"
        );
    }
}

#[test]
fn typestate_verified_kernel_is_running_code() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let typestate = source_text(&root.join("src/core/typestate.rs"));

    for required in [
        "verus!",
        "pub fn context_shape_core",
        "pub fn context_lookup_core",
        "context_validated_only",
        "context_lookup_exact",
    ] {
        assert!(
            typestate.contains(required),
            "typestate file is missing verified-kernel detail {required:?}"
        );
    }

    for required in [
        "context_shape_core()",
        "role_eq_core(o.role, role)",
        "key_eq_core(o.key, *key)",
        "pub fn has_offer_from(&self, owner: FactId, role: Role, key: &Key) -> bool",
    ] {
        assert!(
            typestate.contains(required),
            "runtime typestate code does not delegate to verified-kernel detail {required:?}"
        );
    }
}

#[test]
fn offer_verified_kernel_is_running_code() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let offer = source_text(&root.join("src/core/offer_unproven.rs"));

    for required in [
        "verus!",
        "pub fn asserted_edge_shape_core",
        "pub fn asserted_edge_core",
        "pub fn validate_shape_core",
        "pub fn validate_edge_core",
        "asserted_edge_address_shape",
        "validate_preserves_offer_address",
        "validated_offer_typestate_only",
    ] {
        assert!(
            offer.contains(required),
            "offer file is missing verified-kernel detail {required:?}"
        );
    }

    for required in [
        "asserted_edge_core(edge_kind_to_core(kind))",
        "validate_edge_core(TypedEdgeCore",
    ] {
        assert!(
            offer.contains(required),
            "runtime offer code does not delegate to verified-kernel detail {required:?}"
        );
    }
}

#[test]
fn index_effects_admit_verified_kernels_are_running_code() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));

    let index = source_text(&root.join("src/core/index_unproven.rs"));
    for required in [
        "verus!",
        "pub fn index_contract_core",
        "index_asserted_only",
        "index_lookup_discovery_only",
        "index_lookup_contract",
    ] {
        assert!(
            index.contains(required),
            "index file is missing verified-kernel detail {required:?}"
        );
    }

    let effects = source_text(&root.join("src/core/effects_unproven.rs"));
    for required in [
        "verus!",
        "pub fn effect_payload_core",
        "effect_payloads_carry_no_validated_state",
    ] {
        assert!(
            effects.contains(required),
            "effects file is missing verified-kernel detail {required:?}"
        );
    }

    let admit = source_text(&root.join("src/core/admit_unproven.rs"));
    for required in [
        "verus!",
        "pub fn admission_core",
        "pub fn admission_plan",
        "pub struct AdmissionPlan",
        "admission_surface_contract",
        "admission_core(plan.durable())",
        "records_id_computation_step",
        "admission.durable_write_requested",
    ] {
        assert!(
            admit.contains(required),
            "admission file is missing verified-kernel/runtime detail {required:?}"
        );
    }
    for forbidden in [
        "admit_establishes_id_body",
        "id_from_canonical_bytes",
        "asserted_edges_from_extract",
        "admission.writes_fact_bytes",
    ] {
        assert!(
            !admit.contains(forbidden),
            "admission file must not retain overclaiming surface name {forbidden:?}"
        );
    }
}

#[test]
fn engine_turn_play_proof_status_is_honest() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));

    let engine = source_text(&root.join("src/core/engine_unproven.rs"));
    for required in [
        "pub struct EngineStateCore",
        "pub struct EngineDependencyCore",
        "pub closed spec fn engine_invariant",
        "pub closed spec fn dependency_provenance",
        "pub closed spec fn dependency_edge_for",
        "pub closed spec fn state_promote_offer",
        "pub enum EngineTransitionCore",
        "RecordDependency",
        "pub proof fn engine_single_transition_preserves_invariant",
        "pub proof fn engine_transition_trace_preserves_invariant",
        "pub proof fn engine_transition_preserves_validated_context_provenance",
        "pub proof fn engine_promotes_only_valid_owner_offers",
        "pub proof fn engine_context_offers_have_valid_owners",
        "pub proof fn record_dependency_preserves_invariant",
        "pub proof fn engine_dependency_edge_has_valid_provider",
        "pub fn runtime_fact_id_eq_core",
        "pub fn runtime_queue_contains_id",
        "pub fn runtime_enqueue_id_core",
        "dependencies: Vec<RecordedDependency>",
        "pub fn dependencies(&self) -> &[RecordedDependency]",
        "pub fn validated(&self) -> &[ValidatedOffer]",
        "pub(crate) fn projector_state(&self) -> &P::State",
        "let out = P::project(&admitted, self.collect(&edges));",
        "debug_assert!(!interface.project_has_state)",
        "runtime_context_offer_allowed_core",
        "runtime_record_dependency_core",
        "runtime_engine_invariant_holds_core",
        "pub fn runtime_invariant_holds(&self) -> bool",
        "pub fn ensure_runtime_invariant(&self, phase: &str) -> Result<(), String>",
        "runtime_promote_offer_key_core",
        "runtime_validated_offer_for_has_valid_owner",
        "runtime_dependency_has_valid_provider",
        "self.record_dependencies(id, &edges)",
        "!runtime_fact_id_eq_core(fact_id(&bytes), id)",
        "P::encode(&item) != bytes",
        "if !runtime_projector_update_owner_gate_core(projected_id, P::update_owner(update))",
        "self.ensure_projector_updates_owned(id, &updates)?",
        "self.promote_valid_offers_for(id, &edges)",
        "runtime_promote_offer_key_core",
        "P::decode(&emitted.bytes)",
    ] {
        assert!(
            engine.contains(required),
            "engine file is missing verified-kernel/runtime detail {required:?}"
        );
    }
    assert!(
        !engine.contains("pub fn projector_state(&self) -> &P::State"),
        "engine must not expose generic projector state publicly"
    );

    let play = source_text(&root.join("src/core/play_unproven.rs"));
    for forbidden in [
        "use std::collections::HashMap",
        "Result<HashMap<FactId, Validity>, String>",
        "fn validity_map",
    ] {
        assert!(
            !play.contains(forbidden),
            "core play should expose the Vec-backed validity index, not {forbidden:?}"
        );
    }
    for forbidden in [
        "pub fn engine_step_core",
        "pub fn engine_drain_prefix_core",
        "pub fn engine_admission_core",
        "pub fn engine_lookup_core",
        "pub fn engine_project_gate_core",
        "pub fn engine_promotion_uniqueness_core",
        "pub fn engine_emitted_fact_core",
        "pub proof fn engine_step_preserves_invariant",
        "pub proof fn engine_drain_prefix_sound",
        "pub proof fn engine_admit_local_establishes_id_body",
        "pub proof fn engine_admit_loaded_establishes_id_body",
        "pub proof fn engine_lookup_is_discovery_only",
        "EngineStepCore",
        "EngineDrainPrefixCore",
        "EngineAdmissionCore",
        "EngineLookupCore",
        "EngineProjectGateCore",
        "EnginePromotionUniquenessCore",
        "EngineEmittedFactCore",
    ] {
        assert!(
            !engine.contains(forbidden),
            "engine file must not expose boolean-summary proof wrapper {forbidden:?}"
        );
    }

    let turn = source_text(&root.join("src/core/turn_unproven.rs"));
    for required in [
        "verus!",
        "pub fn turn_core",
        "pub fn turn_dispatch_core",
        "pub fn effect_dispatch_core",
        "pub fn drain_outcome_core",
        "pub enum EngineWork",
        "pub enum DrainOutcome",
        "pub fn pop_next_work",
        "pub fn apply_work",
        "pub fn drain_with_status",
        "engine.ensure_runtime_invariant(\"before turn\")?",
        "engine.ensure_runtime_invariant(\"after turn\")?",
        "turn_surface_contract",
        "effect_payload_core(",
        "index_contract_core()",
    ] {
        assert!(
            turn.contains(required),
            "turn file is missing verified-kernel/runtime detail {required:?}"
        );
    }

    let play = source_text(&root.join("src/core/play_unproven.rs"));
    for required in [
        "verus!",
        "pub fn replay_surface_core",
        "replay_report_surface_contract",
        "src/core/turn_unproven.rs::drain_with_status",
        "ensure_runtime_invariant(\"before replay report\")",
    ] {
        assert!(
            play.contains(required),
            "play file is missing verified-kernel/runtime detail {required:?}"
        );
    }
    for forbidden in [
        "turn_core(true)",
        "replay_report_core(true",
        "replay_report_core(",
        "replay_report_spec(",
        "reports_engine_validity: drain_completed",
    ] {
        assert!(
            !turn.contains(forbidden) && !play.contains(forbidden),
            "turn/play must not use boolean-summary proof-status pattern {forbidden:?}"
        );
    }
}

#[test]
fn link_project_verified_kernel_is_running_code() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let project = source_text(&root.join("src/facts/link/project.rs"));
    let manifest = source_text(&root.join("Cargo.toml"));

    for required in [
        "verus!",
        "codec_flag_core",
        "canonical_link_bytes_round_trip",
        "link_encode_bytes_core",
        "link_decode_header_core",
        "link_decode_bytes_core",
        "link_codec_layout_core",
        "decode_header_accepts_only_canonical_layout",
        "codec_layout_rejects_bad_tag",
        "codec_layout_rejects_bad_flags",
        "codec_layout_rejects_truncation",
        "codec_layout_rejects_extra_bytes",
        "LINK_CONTENT_BYTES",
        "LINK_WIRE_BYTES",
        "fixed_link_content",
        "valid_fixed_id_slot",
        "valid_fixed_content",
        "pub fn project_link_core",
        "pub fn extract_link_core",
        "child_extraction_offer_and_need_same_root",
        "valid_child_requires_declared_parent_context",
        "valid_child_projection_uses_declared_context_and_emits_self_offer",
        "valid_projection_statement_equals_extracted_offer",
        "valid_child_requires_validated_same_root_parent",
        "link_chain_to_anchor",
        "chain_dependencies_recorded_in_core",
        "root_link_chain_to_anchor",
        "child_extends_link_chain",
        "replay_preserves_supplied_link_chain_to_anchor",
        "core_recorded_link_chain_has_only_valid_links",
        "validated_link_offer_statement_to_owner_from_engine",
        "projection_update_owner_is_self",
        "valid_projection_statement_owned_by_projected_link",
        "valid_projection_statement_to_owner_and_root",
        "link_from_params_constructs_only_link_fields",
        "apply_update_is_insert_ignore_by_link_id",
        "pub fn projected_report_core",
        "complete_child_report_requires_complete_same_root_parent",
        "singleton_projected_ids_core",
        "child_projected_ids_core",
        "singleton_projected_ids_are_exact",
        "child_projected_ids_are_parent_plus_self",
        "pub fn link_emitted_fact_count_core",
        "valid_child_preserves_claimed_root",
        "malformed_projection_is_invalid",
    ] {
        assert!(
            project.contains(required),
            "link project file is missing verified-kernel detail {required:?}"
        );
    }

    for required in [
        "project_link_core(",
        "extract_link_core(",
        "link_from_params_core(",
        "link_update_apply_core(",
        "codec_flag_core(",
        "link_codec_layout_core(",
        "link_encode_bytes_core(",
        "link_decode_header_core(",
        "link_decode_bytes_core(",
        "singleton_projected_ids_core(",
        "child_projected_ids_core(",
        "link_core_for(id, l.prev, l.root)",
        "validity_from_core(projection.validity)",
        "Verified below in this file",
    ] {
        assert!(
            project.contains(required),
            "runtime link projector does not delegate to local verified-kernel detail {required:?}"
        );
    }

    assert!(
        root.join("src/facts/link/project.rs").exists(),
        "project.rs should exist once every link project invariant is proven"
    );
    assert!(
        !root.join("src/facts/link/project_unproven.rs").exists(),
        "project_unproven.rs must not remain after link project invariants are complete"
    );
    for forbidden in [
        "end_to_end_validated_link_offer_statement_to_owner",
        "end_to_end_valid_link_has_same_root_chain",
        "decode_encode_round_trip",
        "encode_decode_round_trip",
        "id_from_canonical_bytes",
        "parent_chain_to_anchor",
        "runtime_engine_refines_transition_trace",
        "link_chain_composition_core(",
        "link_chain_composition_core(link, true, parent_state.complete)",
    ] {
        assert!(
            !project.contains(forbidden),
            "link project must not expose overclaiming wrapper {forbidden:?}"
        );
    }

    assert!(
        manifest.contains("[package.metadata.verus]") && manifest.contains("verify = true"),
        "Cargo manifest must keep cargo-verus verification enabled"
    );
}

#[test]
fn link_project_proof_audit_is_structural_not_prose_status() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let project = source_text(&root.join("src/facts/link/project.rs"));

    let invariant_block = doc_between(
        &project,
        "Invariant checklist (Verus):",
        "Imported theorem checklist:",
    );
    let imported_block = doc_between(
        &project,
        "Imported theorem checklist:",
        "Local theorem checklist:",
    );
    let local_block = doc_between(&project, "Local theorem checklist:", "Proof strategy:");
    for (name, block) in [
        ("invariant checklist", invariant_block.as_str()),
        ("local theorem checklist", local_block.as_str()),
    ] {
        assert!(
            !block.contains("- [ ]"),
            "link project {name} must not contain unchecked local proof items"
        );
    }
    assert!(
        !imported_block.contains("- [ ]"),
        "link project imported checklist must not expose unchecked runtime bridge items"
    );
    for required_runtime_dependency in [
        "- [x] `core::engine` runtime bridge",
        "- [x] `core::turn` runtime bridge",
        "- [x] `core::play` runtime bridge",
    ] {
        assert!(
            imported_block.contains(required_runtime_dependency),
            "link project imported checklist must expose checked runtime bridge item {required_runtime_dependency:?}"
        );
    }

    for required_symbol in [
        "link_encode_bytes_core",
        "link_decode_header_core",
        "link_decode_bytes_core",
        "decode_header_accepts_only_canonical_layout",
        "validated_link_offer_statement_to_owner_from_engine",
        "root_link_chain_to_anchor",
        "child_extends_link_chain",
        "replay_preserves_supplied_link_chain_to_anchor",
        "chain_dependencies_recorded_in_core",
        "core_recorded_link_chain_has_only_valid_links",
        "link_derivable_from_recorded_dependencies",
        "link_transitive_validity_closure",
        "derivable_link_has_transitive_validity",
    ] {
        assert!(
            rust_symbol_exists(&project, required_symbol),
            "link project proof is missing required symbol {required_symbol}"
        );
    }

    for stale in [
        "runtime codec identity",
        "validated-store provenance theorem is still owned by core/replay",
        "The local link theorem is a conditional induction step",
        "Completion plan for unchecked items:",
        "Replace the caller-supplied `parent_chain_to_anchor: bool`",
        "runtime_engine_refines_transition_trace",
        "Rename this file to `project.rs` only after",
    ] {
        assert!(
            !project.contains(stale),
            "link project should not retain stale proof-status prose {stale:?}"
        );
    }
}

#[test]
fn link_project_keeps_local_theorems_out_of_imported_checklist() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let project = source_text(&root.join("src/facts/link/project.rs"));

    let imported = doc_section(&project, "Imported theorem checklist:");
    for forbidden in [
        "Local link same-root extraction/projection kernel",
        "Local link sequence composition step",
        "Local link output/read-model kernel",
        "Link-owned derivable-chain transitive validity over decoded links",
    ] {
        assert!(
            !imported.contains(forbidden),
            "local theorem {forbidden:?} must not be listed as an imported theorem"
        );
    }

    let local = doc_section(&project, "Local theorem checklist:");
    for required in [
        "Local link same-root extraction/projection kernel",
        "Local link sequence composition step",
        "Local link output/read-model kernel",
    ] {
        assert!(
            local.contains(required),
            "local theorem checklist is missing {required:?}"
        );
    }
}

#[test]
fn link_project_imported_theorems_point_to_existing_symbols() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let project = source_text(&root.join("src/facts/link/project.rs"));
    let imported = doc_section(&project, "Imported theorem checklist:");

    for (owner_file, symbol) in [
        ("src/core/item_unproven.rs", "fact_id_content_address"),
        ("src/core/offer_unproven.rs", "asserted_edge_address_shape"),
        ("src/core/typestate.rs", "context_lookup_exact"),
        (
            "src/core/engine_unproven.rs",
            "engine_transition_preserves_validated_context_provenance",
        ),
        (
            "src/core/engine_unproven.rs",
            "engine_transition_trace_preserves_invariant",
        ),
        (
            "src/core/engine_unproven.rs",
            "engine_validated_offer_for_has_valid_owner",
        ),
        (
            "src/core/engine_unproven.rs",
            "engine_dependency_edge_has_valid_provider",
        ),
        (
            "src/core/engine_unproven.rs",
            "runtime_engine_invariant_holds_core",
        ),
        ("src/core/engine_unproven.rs", "ensure_runtime_invariant"),
        ("src/core/turn_unproven.rs", "turn_with_storage"),
        ("src/core/turn_unproven.rs", "apply_effect"),
        ("src/core/turn_unproven.rs", "drain_with_status"),
        (
            "src/core/play_unproven.rs",
            "replay_reports_engine_validity",
        ),
    ] {
        assert!(
            imported.contains(symbol),
            "link imported theorem checklist must mention {symbol}"
        );
        let owner_text = source_text(&root.join(owner_file));
        assert!(
            rust_symbol_exists(&owner_text, symbol),
            "{owner_file} must define imported theorem symbol {symbol}"
        );
    }
}

#[test]
fn link_fact_family_contracts_are_strict_and_role_local() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let files = [
        "src/facts/link/mod.rs",
        "src/facts/link/api_unproven.rs",
        "src/facts/link/cli_unproven.rs",
        "src/facts/link/project.rs",
    ];

    for file in files {
        let text = source_text(&root.join(file));
        assert!(
            text.contains("Fact-family contract (do not weaken):"),
            "{file} is missing the strict fact-family contract"
        );
        assert!(
            text.contains("do not weaken") || text.contains("Do not weaken"),
            "{file} must make the contract's stability explicit"
        );
    }

    let family_mod = uncommented_source(&source_text(&root.join("src/facts/link/mod.rs")));
    assert!(
        !root.join("src/facts/link/author_unproven.rs").exists(),
        "link author module must not be reintroduced; deterministic construction belongs in project"
    );
    assert!(
        !family_mod.contains("author_unproven"),
        "link/mod.rs must not export an author module"
    );
    for forbidden in ["pub fn ", "pub struct ", "pub enum "] {
        assert!(
            !family_mod.contains(forbidden),
            "link/mod.rs must remain re-export-only; found {forbidden:?}"
        );
    }

    let api = uncommented_source(&source_text(&root.join("src/facts/link/api_unproven.rs")));
    assert!(api.contains("pub fn chain_report("));
    assert!(api.contains("Replay::<LinkProjector>::new"));
    for forbidden in [
        "link_from_params",
        "admit::<",
        "insert_asserted",
        "flush_fact",
        "project_one",
        "Context",
        "ValidatedOffer",
    ] {
        assert!(
            !api.contains(forbidden),
            "reporting must not contain construction/projection concern {forbidden:?}"
        );
    }

    let cli = uncommented_source(&source_text(&root.join("src/facts/link/cli_unproven.rs")));
    assert!(cli.contains("link_from_params(at, prev, root, label)"));
    assert!(
        !cli.contains("chain_report(idx, parent)"),
        "CLI construction must not derive child root from reports"
    );
    assert!(cli.contains("admit::<LinkProjector>"));
    assert!(cli.contains("let r = chain_report(idx, id)?;"));
    for forbidden in [
        "Link {",
        "insert_asserted",
        "flush_fact",
        "LinkState",
        "Validity",
        "Context",
        "ValidatedOffer",
        ".project(",
    ] {
        assert!(
            !cli.contains(forbidden),
            "CLI must not contain fact semantics/proof concern {forbidden:?}"
        );
    }

    let project = uncommented_source(&source_text(&root.join("src/facts/link/project.rs")));
    for required in [
        "pub struct Link",
        "pub struct LinkState",
        "pub struct LinkProjector",
        "pub fn link_from_params(",
        "impl Projector for LinkProjector",
        "fn encode(",
        "fn decode(",
        "fn extract(",
        "fn project(",
        "ctx.has_offer_from(parent, LINK, &valid_link_key(parent, root))",
    ] {
        assert!(
            project.contains(required),
            "project module is missing semantic owner item {required:?}"
        );
    }
    for forbidden in [
        "Index",
        "SqliteIndex",
        "admit::<",
        "chain_report",
        "author(",
        "replay::<",
        "to_hex",
        "from_hex",
    ] {
        assert!(
            !project.contains(forbidden),
            "project module must not contain storage/UI/app-admission concern {forbidden:?}"
        );
    }
}

#[test]
fn proof_strategy_collector_extracts_source_blocks() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let out = Command::new("python3")
        .arg(root.join("scripts/collect_proof_strategies.py"))
        .current_dir(root)
        .output()
        .expect("run proof strategy collector");

    assert!(
        out.status.success(),
        "collector failed\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("# Proof Strategy Extract"));
    assert!(stdout.contains("src/core/engine_unproven.rs"));
    assert!(stdout.contains("src/facts/link/project.rs"));
    assert!(stdout.contains("statement-to-owner lemma"));
}

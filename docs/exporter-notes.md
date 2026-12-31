# Exporter design notes

The exporter accepts ordinary unescaped dotted module names, using the installed
Lean version's identifier predicates, including supported Unicode letters and
subscripts (e.g. `Réseau.Δ₁`). It rejects `!` and `?` in module components
because Lean rejects those nonportable filenames, and does not accept escaped
components or filesystem paths. The source planner's supported header syntax is
broader than the snapshot module-name subset. It imports **trusted, already-built**
modules using the installed Lean compiler. It does not invoke Lake, build any
source, fetch dependencies, execute target source text, or enable environment-extension
initializers. It is **not a sandbox**: only supply modules and search paths you
trust. Loading compiled artifacts uses Lean's normal deserialization and import
machinery. A missing or incompatible artifact, ambiguous defining-module record,
or malformed argument is an error, not a fabricated empty snapshot.

## Invocation

Use the same Lean executable and its corresponding built dependencies:

    LEAN_PATH=/path/to/built/lib/lean /path/to/lean --run src/leanproofaudit/Export.lean My.Module

The application CLI uses the canonical exporter bundled with its Python package
by default, or an explicitly supplied trusted `--exporter` path. It passes
arguments directly, not through a shell. The exporter itself deduplicates and
sorts multiple module names. The exporter emits a single
JSON object to standard output and reports errors through Lean's normal failure
mechanism. It reports the exact Lean release string plus git commit in
`lean_version`, with the separate commit and release version in metadata.
The importer uses the executable's own standard library search path plus
`LEAN_PATH`.

## Declaration scope and visibility

The full private import view is requested with `loadExts := false`. The defining
module is obtained from actual imported module data and the kernel environment's
ownership mapping, not guessed from a name prefix. Only declarations belonging
to the selected modules are exported; transitive imports are used only to
resolve references. Kernel declarations emitted by the compiler are retained.
The metadata contains an independently counted stored kernel declaration
inventory for each selected module; the actual emitted row count must match.
The module's parallel constant-name and constant-info tables must agree. Each
selected stored declaration must match the actual merged kernel declaration,
including exact type and stored-value expressions (binder names and modes),
rather than only the environment's ownership index. An empty selected module is explicitly
counted as zero, not invented declarations, and cannot certify a nonempty API.
IR-only/code-generator-only names that have no kernel ConstantInfo are not
included.

Lean permits compatible theorem realizations with the same name in different
modules. In the merged import environment, the chosen proof can come from a
different module than the first ownership record. If a selected declaration's
stored information differs from the merged declaration, the exporter rejects
the entire snapshot instead of attributing the merged proof to the wrong
module. Two otherwise compatible declarations with different stored proof
expressions may therefore be rejected; the tool deliberately fails closed in
that case.

Visibility is an operational classification, not a guarantee of a stable public
API. Private names are recognized with Lean's private-name predicate; internal
names use Lean's internal-detail convention (including compiler-generated
suffixes); otherwise membership in the module's actual exported .olean
constant table determines public versus private. Legacy files and generated
names may not express the author's intended accessibility or API commitments.
A genuinely public user-written name resembling an internal name may be
classified as internal. The strict comparison option is appropriate when
private and generated declaration preservation also matters.

## Structural representation

Type and stored definition/opaque values are represented as deterministic JSON
arrays serialized into strings (`leanproofaudit.expr/v1`). Every expression
constructor has an explicit tag. Names in expression trees retain the
distinction between string and numeric components, binder names/modes and
universe parameters are preserved, and bound-variable indices, literal values,
projections and let flags are explicit. Elaborator metadata (`mdata`, including
source locations) is removed. No pretty-printer or textual source parser
determines the type or value.

Theorem bodies are deliberately omitted from `value_repr`, although actual
proof bodies are followed when computing reachable axioms. Axioms, inductive
types, constructors, recursors and quotient primitives do not have an ordinary
stored definition value in ConstantInfo; their `value_repr` is null. The
exporter does not separately serialize the remaining inductive/recursor
metadata, theorem bodies, environment extensions, compiler IR, reducibility
hints or safety attributes. Compare the representation only across the same
Lean version/commit and exporter representation version. Different strings
can reflect benign syntactic changes, and matching strings do not establish
semantic equivalence, proof correctness or API compatibility on their own.

## Reachable axioms

For every exported kernel constant we walk the actual reachable constants in
the merged imported kernel environment from its type and stored value,
including theorem bodies, mutually defined inductive families and constructor
types, and recursor reduction rules. Axiom
declarations encountered are included by name. The result is a sorted set.
The comparison layer distinguishes newly reachable disallowed axioms from
pre-existing dependencies by default; its strict-axioms policy can instead
check the candidate's complete reachable axiom set. A null set is unknown,
never clean.
The worklist tracks visited names, so recursive references terminate. Completed
closures are cached only after full traversal; no partially computed cycle
result is accepted. Missing constants or open expressions produce null rather
than the empty set. The empty set means that this traversal resolved all
encountered constants and found no axiom declaration.

This is a deliberately conservative structural reachability audit, not
evaluating or re-checking proofs. It may include axioms from a stored
expression even if a reduction would remove that dependency. Imported
declarations are trusted artifacts; it is not a test of the soundness of Lean,
its compiler, native code, unsafe features, or external effects. It is not
intended to exactly duplicate every detail of Lean's own #print axioms policy.
Reachability describes the actual merged import environment, not a reconstruction
of each module's historical compilation context. For example, a dependency
with multiple compatible realizations may have a different merged proof from
the one originally visible to a compiled module. The selected-declaration
consistency check does not independently authenticate every dependency's
historical realization.
The full private import and structural expression traversal may be expensive
for large environments; this initial exporter is designed for small selected
module scopes.

## Operational notes

The exporter does not call Lean's initializer-execution permission, nor load
extensions for target modules. This is an intentional policy, not a security
guarantee. The toolchain's compiled import data must be available on the
explicit search paths, and the process needs sufficient memory for the full
private dependency environment. One-shot execution retains imported compacted
regions until process exit rather than freeing referenced memory early.

## Repeatable smoke check

With Lean 4.37.0 (commit 8ace68f13a4e75a6379035dc8cb6366221ca8c1d), the exporter
itself passed a warning-as-error elaboration check. Reading the already-built
module *Init.Data.Nat.Basic* returned 481 unique, sorted declarations defined
in that module; the independent module count agreed and every axiom closure
was resolved. Two separate invocations produced identical JSON bytes. An absent
module failed with a nonzero process exit rather than a fabricated snapshot.
The small native fixture suite separately exercises changes in bodies, types,
visibility and axiom dependencies. These checks are not a coverage claim
for arbitrary Lean libraries.

### Empty versus unavailable axiom information

A missing built module or missing required private/server part of a
module-system artifact causes Lean's full-private importer to fail before a
snapshot is emitted. This follows the Lean 4.37 import API: module-system
imports load all required parts for the private view, while legacy .olean
artifacts carry their complete kernel data in the single part. The exporter
does not substitute the abstract exported view for missing private bodies.

For a successfully loaded ConstantInfo, Lean's value accessor with
allowOpaque=true returns stored expressions for definitions, theorems and
opaque constants (even if a normal named import would not expose them).
The axiom traversal follows that expression; display omission of a theorem
body is independent of this traversal. A declaration whose actual ConstantInfo
is an axiom is recorded as an axiom itself, never assumed proven merely because
there is no body. Inductives, constructors, recursors and primitive quotient
constants lack an ordinary definition value; the traversal still uses their
available types, constructors/families and stored recursor rules as applicable.
An empty closure for such a declaration means no axiom declaration was reached
by those available expressions, not that an absent value was an empty proof.

For example, the actual Init.Data.Nat.Basic smoke snapshot contains
Nat.add_assoc as a public theorem with omitted value_repr and resolved empty
axioms, and Nat.add_assoc._f as an internal definition with a non-null
structural value. They are not interpreted as the same kind of declaration.
Any unresolved referenced name or expression containing free variables or
metavariables takes the explicit null branch; this also propagates through any
dependent traversal. If the target cannot be enumerated consistently, the
whole snapshot fails. These missing-reference branches were checked against the
implementation and official import API; no deliberately corrupted compiled
artifact was loaded. The exporter assumes well-formed, trusted artifacts and
does not independently validate their kernel encodings or authenticity.

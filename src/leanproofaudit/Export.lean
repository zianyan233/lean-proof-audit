import Lean

/-!
  LeanProofAudit's v1 exporter. Reads trusted built modules using Lean's own
  import API. It does not elaborate project source or build dependencies.
  See docs/exporter-notes.md for the exact representation and limitations.
-/

open Lean

namespace LeanProofAudit

private def node (tag : String) (fields : Array Json := #[]) : Json :=
  .arr (#[.str tag] ++ fields)

-- Preserve the *kind* of every name component, not just its display spelling.
private def nameTerm : Name → Json
  | .anonymous => node "anonymous"
  | .str p part => node "str" #[nameTerm p, .str part]
  | .num p part => node "num" #[nameTerm p, toJson part]

private def levelTerm : Level → Json
  | .zero => node "zero"
  | .succ u => node "succ" #[levelTerm u]
  | .max u v => node "max" #[levelTerm u, levelTerm v]
  | .imax u v => node "imax" #[levelTerm u, levelTerm v]
  | .param n => node "param" #[nameTerm n]
  | .mvar n => node "mvar" #[nameTerm n.name]

private def binderLabel : BinderInfo → Json
  | .default => .str "explicit"
  | .implicit => .str "implicit"
  | .strictImplicit => .str "strictImplicit"
  | .instImplicit => .str "instImplicit"

-- No pretty-printing context or hash is needed. Ignore elaborator-only metadata,
-- including source locations, but preserve binder names, modes, and let flags.
private def exprTerm : Expr → Json
  | .bvar i => node "bvar" #[toJson i]
  | .fvar i => node "fvar" #[nameTerm i.name]
  | .mvar i => node "mvar" #[nameTerm i.name]
  | .sort u => node "sort" #[levelTerm u]
  | .const n us => node "const" #[nameTerm n, .arr (us.toArray.map levelTerm)]
  | .app f a => node "app" #[exprTerm f, exprTerm a]
  | .lam n t b bi => node "lam" #[nameTerm n, exprTerm t, exprTerm b, binderLabel bi]
  | .forallE n t b bi =>
    node "forall" #[nameTerm n, exprTerm t, exprTerm b, binderLabel bi]
  | .letE n t v b nd =>
    node "let" #[nameTerm n, exprTerm t, exprTerm v, exprTerm b, toJson nd]
  | .lit (.natVal v) => node "nat" #[toJson v]
  | .lit (.strVal v) => node "string" #[.str v]
  | .mdata _ e => exprTerm e
  | .proj n i e => node "proj" #[nameTerm n, toJson i, exprTerm e]

private def exprRepr (e : Expr) : String :=
  (exprTerm e).compress

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

-- Opaque values are available in the full private data. Theorem bodies remain
-- intentionally absent from the snapshot (they are traversed for axioms).
private def valueRepr (ci : ConstantInfo) : Option String :=
  match ci with
  | .defnInfo d => some (exprRepr d.value)
  | .opaqueInfo d => some (exprRepr d.value)
  | _ => none

-- A merged import can choose a different, compatible realization of a theorem
-- while retaining the first module's ownership index. Compare actual stored
-- declarations, including binder annotations (Expr BEq alone ignores them).
private def sameStoredValue (a b : ConstantInfo) : Bool :=
  match a.value? (allowOpaque := true), b.value? (allowOpaque := true) with
  | some x, some y => x.equal y
  | none, none => true
  | _, _ => false

private def sameRecursorRules : List RecursorRule → List RecursorRule → Bool
  | [], [] => true
  | x :: xs, y :: ys => x.rhs.equal y.rhs && sameRecursorRules xs ys
  | _, _ => false

private def sameStoredInfo (a b : ConstantInfo) : Bool :=
  a == b && a.type.equal b.type && sameStoredValue a b &&
    (match a, b with
     | .recInfo x, .recInfo y => sameRecursorRules x.rules y.rules
     | _, _ => true)

private def badExpr (e : Expr) : Bool :=
  e.hasFVar || e.hasMVar

private structure Edges where
  isAxiom : Bool
  refs : Array Name

-- Explicitly cover declaration types, every stored value (including theorem
-- proofs), inductive constructors, and recursor reduction rules. Built-in
-- quotient declarations have a type but no expression body.
private def directEdges (ci : ConstantInfo) : Option Edges := do
  if badExpr ci.type then failure
  let mut refs := ci.type.getUsedConstants
  if let some value := ci.value? (allowOpaque := true) then
    if badExpr value then failure
    refs := refs ++ value.getUsedConstants
  match ci with
  | .inductInfo i => refs := refs ++ i.ctors.toArray ++ i.all.toArray
  | .ctorInfo c => refs := refs.push c.induct
  | .recInfo r =>
    refs := refs ++ r.all.toArray
    for rule in r.rules do
      if badExpr rule.rhs then failure
      refs := (refs.push rule.ctor) ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return { isAxiom := ci.isAxiom, refs }

private structure AxiomCaches where
  edges : IO.Ref (Std.HashMap Name (Option Edges))
  completed : IO.Ref (Std.HashMap Name (Option (Array Name)))

private def mkCaches : IO AxiomCaches := do
  return { edges := ← IO.mkRef {}, completed := ← IO.mkRef {} }

private def lookupEdges (env : Kernel.Environment) (cache : AxiomCaches)
    (n : Name) : IO (Option Edges) := do
  if let some info := (← cache.edges.get).get? n then
    return info
  let result := (env.find? n).bind directEdges
  cache.edges.modify (·.insert n result)
  return result

-- A worklist, rather than recursive memoization with partial cycle results.
-- Cache only independently completed closures. Missing referenced constants
-- produce unknown, never the empty axiom set.
private def axiomNames (env : Kernel.Environment) (cache : AxiomCaches)
    (root : Name) : IO (Option (Array Name)) := do
  if let some result := (← cache.completed.get).get? root then
    return result
  let mut pending := #[root]
  let mut visited : NameSet := {}
  let mut axioms : NameSet := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if visited.contains n then continue
    visited := visited.insert n
    if let some known := (← cache.completed.get).get? n then
      match known with
      | none =>
        cache.completed.modify (·.insert root none)
        return none
      | some ns =>
        for a in ns do
          axioms := axioms.insert a
    else
      let some edges ← lookupEdges env cache n | do
        cache.completed.modify (·.insert root none)
        return none
      if edges.isAxiom then
        axioms := axioms.insert n
      pending := pending ++ edges.refs
  let result := some axioms.toArray
  cache.completed.modify (·.insert root result)
  return result

-- "public" means membership in the normal exported .olean constant table,
-- not a promise of a stable API. Compiler/internal and private name conventions
-- take precedence; everything else not in that table is private.
private def visibility (exported : NameSet) (n : Name) : String :=
  if isPrivateName n then "private"
  else if n.isInternalDetail then "internal"
  else if exported.contains n then "public"
  else "private"

private def sortedStrings (xs : Array String) : Array String :=
  xs.qsort (fun a b => decide (a < b))

private def ensureDistinct (label : String) (xs : Array String) : IO Unit := do
  let mut seen : Std.HashSet String := {}
  for x in xs do
    if seen.contains x then
      throw (IO.userError s!"duplicate rendered {label}: {x}")
    seen := seen.insert x

private def validComponent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: tail => Lean.isIdFirst c &&
      -- Accept Lean's ordinary Unicode identifiers (e.g. Δ₁), but retain
      -- the exclusion of !/? because Lean rejects those module filenames
      -- as nonportable. Escaped components and path syntax remain excluded.
      tail.all (fun k => Lean.isIdRest k && k != '!' && k != '?')

private def moduleName (s : String) : IO Name := do
  let parts := s.splitOn "."
  unless !parts.isEmpty && parts.all validComponent do
    throw (IO.userError s!"expected a plain dotted Lean module name, got: {s}")
  return parts.foldl Name.str .anonymous

private structure Entry where
  name : String
  data : Json

private def makeEntry (env : Kernel.Environment) (cache : AxiomCaches)
    (mod : Name) (exported : NameSet) (ci : ConstantInfo) : IO Entry := do
  let n := ci.name.toString
  let levels := ci.levelParams.toArray.map (fun p => p.toString)
  ensureDistinct "universe parameter" levels
  let ax ← axiomNames env cache ci.name
  let axiomJson ← match ax with
    | none => pure Json.null
    | some axs => do
      let strings := sortedStrings (axs.map (fun a => a.toString))
      ensureDistinct "axiom" strings
      pure (toJson strings)
  return {
    name := n
    data := Json.mkObj [
      ("name", .str n),
      ("module", .str mod.toString),
      ("kind", .str (kind ci)),
      ("visibility", .str (visibility exported ci.name)),
      ("universe_params", toJson levels),
      ("type_repr", .str (exprRepr ci.type)),
      ("value_repr", match valueRepr ci with | none => Json.null | some v => .str v),
      ("axioms", axiomJson)
    ]
  }

-- Check the actual primary path selected by Lean, not a second implementation
-- of its package search. This is a location guard for a trusted stable build,
-- not an attestation of file bytes, companion parts, or transitive imports.
private def moduleOLean (root : Option System.FilePath) (m : Name) : IO System.FilePath := do
  let actual ← findOLean m
  if let some dir := root then
    let expected := (modToFilePath dir m "olean").normalize
    unless actual.normalize == expected do
      throw (IO.userError s!"selected module {m} resolved to '{actual}', expected '{expected}'")
    unless (← actual.symlinkMetadata).type == IO.FS.FileType.file do
      throw (IO.userError s!"selected module {m} is not an ordinary primary .olean: {actual}")
    unless (← realPathNormalized actual) == expected do
      throw (IO.userError s!"selected module {m} has a redirected primary .olean: {actual}")
  return actual

private def snapshot (args : List String) (root : Option System.FilePath := none) : IO Json := do
  if args.isEmpty then
    throw (IO.userError "usage: lean --run Export.lean [--expect-module-root DIR] MODULE [MODULE ...]")
  let mut modules : Array Name := #[]
  let mut seen : NameSet := {}
  for arg in args do
    let m ← moduleName arg
    if !seen.contains m then
      seen := seen.insert m
      modules := modules.push m
  -- Sort by display spelling to match the consumer's deterministic order.
  modules := modules.qsort (fun a b => decide (a.toString < b.toString))
  ensureDistinct "module" (modules.map (fun m => m.toString))
  initSearchPath (← getBuildDir)
  let root ← root.mapM fun dir => do
    let dir ← realPathNormalized dir
    unless ← dir.isDir do
      throw (IO.userError s!"expected module root is not a directory: {dir}")
    return dir
  -- Check all selected primary paths before any of their data is imported.
  if root.isSome then
    for m in modules do
      discard <| moduleOLean root m
  let imports : Array Import := modules.map (fun m => { module := m })
  let env ← importModules imports {} (trustLevel := 0) (loadExts := false)
      (level := .private)
  let kernel := env.toKernelEnv
  let cache ← mkCaches
  let mut entries : Array Entry := #[]
  let mut counts : Array (String × Json) := #[]
  for m in modules do
    let some idx := env.getModuleIdx? m |
      throw (IO.userError s!"module not present after import: {m}")
    let some md := env.header.moduleData[idx]? |
      throw (IO.userError s!"no defining data for module: {m}")
    unless md.constNames.size == md.constants.size do
      throw (IO.userError s!"inconsistent constant table for module: {m}")
    -- The exported table distinguishes private-import-only declarations.
    -- Keep the loaded regions alive for this one-shot process; do not free a
    -- compacted region while a name derived from it can still be referenced.
    let (pub, _region) ← readModuleData (← moduleOLean root m)
    let exported := pub.constNames.foldl (fun (s : NameSet) n => s.insert n) {}
    let countBefore := entries.size
    for (n, stored) in md.constNames.zip md.constants do
      unless stored.name == n do
        throw (IO.userError s!"inconsistent stored declaration name: {n} in {m}")
      let some owner := env.getModuleIdxFor? n |
        throw (IO.userError s!"no defining-module record for {n}")
      unless env.header.moduleNames[owner]? == some m do
        throw (IO.userError s!"ambiguous defining-module record for {n} in {m}")
      let some ci := kernel.find? n |
        throw (IO.userError s!"no kernel declaration for {n} in {m}")
      unless ci.name == n do
        throw (IO.userError s!"inconsistent declaration name: {n}")
      unless sameStoredInfo stored ci do
        throw (IO.userError s!"ambiguous merged declaration differs from stored module data: {n} in {m}")
      entries := entries.push (← makeEntry kernel cache m exported stored)
    unless entries.size - countBefore == md.constNames.size do
      throw (IO.userError s!"incomplete declaration enumeration: {m}")
    counts := counts.push (m.toString, toJson md.constNames.size)
  entries := entries.qsort (fun a b => decide (a.name < b.name))
  ensureDistinct "declaration" (entries.map Entry.name)
  return Json.mkObj [
    ("schema", .str "leanproofaudit.snapshot/v1"),
    ("lean_version", .str (Lean.versionString ++ "+" ++ Lean.githash)),
    ("modules", toJson (modules.map (fun m => m.toString))),
    ("declarations", .arr (entries.map Entry.data)),
    ("metadata", Json.mkObj [
      ("commit", .str Lean.githash),
      ("module_declaration_counts", Json.mkObj counts.toList),
      ("release_version", .str Lean.versionString),
      ("representation", .str "leanproofaudit.expr/v1 (structural JSON string; metadata stripped)"),
      ("visibility_scope", .str "Exported olean membership with private/internal name conventions; not an API stability guarantee."),
      ("axiom_scope", .str "Reachable kernel constants through types, stored values including proofs, inductive/constructor families and recursor rules. Missing or open dependencies yield null."),
      ("import_scope", .str "Full private data of trusted pre-built modules; selected stored declarations checked against merged kernel; axiom traversal uses merged environment; loadExts=false; no source build."),
      ("proof_bodies_excluded", toJson true),
      ("ir_codegen_extra_constants_included", toJson false)
    ])
  ]

def run (args : List String) : IO Unit := do
  let data ← match args with
    | "--expect-module-root" :: dir :: modules => snapshot modules (some ⟨dir⟩)
    | _ => snapshot args
  IO.println data.compress

end LeanProofAudit

def main (args : List String) : IO Unit :=
  LeanProofAudit.run args

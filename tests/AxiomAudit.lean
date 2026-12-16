import HigherToposTheory

/-!
# Axiom audit

Every declaration from a `HigherToposTheory` module may depend only on the standard axioms
`propext`, `Classical.choice` and `Quot.sound`. `lake --wfail build` elaborates this file as part
of the test library, so a custom axiom or a `sorry` anywhere in the Book fails the build. This
check replaces per-file `#print axioms` commands, whose output is informational and fails nothing.

The traversal follows types, definition and proof bodies, and constructors, sharing one visited
set across all roots. Keep this file a non-`module` file: only then are the bodies of imported
theorems visible.
-/

open Lean Elab Command

namespace HigherToposTheoryTests.AxiomAudit

/-- The axioms a Book declaration may depend on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The axioms reachable from `roots` through types, values and constructors. -/
def reachableAxioms (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let push (stack : Array Name) (e : Expr) : Array Name := e.getUsedConstants.foldl (·.push ·) stack
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  let mut stack := roots
  while h : stack.size > 0 do
    let n := stack.back
    stack := stack.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    match ci with
    | .axiomInfo _ => axioms := axioms.insert n
    | .defnInfo v => stack := push (push stack v.type) v.value
    | .thmInfo v => stack := push (push stack v.type) v.value
    | .opaqueInfo v => stack := push (push stack v.type) v.value
    | .quotInfo _ => pure ()
    | .ctorInfo v => stack := push stack v.type
    | .recInfo v => stack := push stack v.type
    | .inductInfo v => stack := v.ctors.foldl (·.push ·) (push stack v.type)
  return axioms

/-- `#assert_standard_axioms P` fails unless every declaration from a module under `P`, and every
declaration of the current file whose name lies under `P`, depends only on `standardAxioms`. -/
elab "#assert_standard_axioms " pfx:ident : command => do
  let pfx := pfx.getId
  let env ← getEnv
  let modules := env.header.moduleNames
  let mut roots : Array Name := #[]
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      if pfx.isPrefixOf modules[idx.toNat]! then
        roots := roots.push n
  for (n, _) in env.constants.map₂.toList do
    if pfx.isPrefixOf n then
      roots := roots.push n
  if roots.isEmpty then
    throwError "no declarations found under {pfx}"
  let bad := (reachableAxioms env roots).toList.filter (!standardAxioms.contains ·)
  unless bad.isEmpty do
    let mut culprits : Array Name := #[]
    for r in roots do
      if culprits.size ≥ 10 then break
      if (← Lean.collectAxioms r).any bad.contains then
        culprits := culprits.push r
    throwError "non-standard axioms {bad} are reachable from {pfx}, for example from \
      {culprits.toList}"

end HigherToposTheoryTests.AxiomAudit

#assert_standard_axioms HigherToposTheory

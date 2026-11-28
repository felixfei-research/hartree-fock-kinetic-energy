import Research
import Lean

/-!
The official Lean kernel-environment collector used by `#print axioms` is
run with a shared visited set over every declaration originating in Research.
This audits the exact union of all transitive dependencies, including private
proofs and generated declarations, without repeatedly traversing Mathlib.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut theoremCount : Nat := 0
  for (name, info) in env.constants.toList do
    let moduleName := match env.getModuleIdxFor? name with
      | some i => env.header.moduleNames[i]!
      | none => env.mainModule
    if (`Research).isPrefixOf moduleName then
      roots := roots.push name
      if let .thmInfo _ := info then
        theoremCount := theoremCount + 1
  let action : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let (_, audit) := (action.run env).run {}
  logInfo m!"AUDITED_DECLARATIONS|{roots.size}"
  logInfo m!"AUDITED_THEOREMS|{theoremCount}"
  for name in audit.axioms.qsort Name.lt do
    logInfo m!"AUDIT_AXIOM|{name}"
    unless #[`propext, `Classical.choice, `Quot.sound].contains name do
      throwError "Unexpected transitive kernel axiom: {name}"

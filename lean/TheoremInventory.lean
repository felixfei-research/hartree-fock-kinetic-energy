import Research
import Lean

/- The inventory is read from the elaborated environment, so nested namespaces
   and dotted declaration names cannot be lost by a text-only name scanner. -/
open Lean in
run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.toList do
    if let .thmInfo _ := info then
      let moduleName := match env.getModuleIdxFor? name with
        | some i => env.header.moduleNames[i]!
        | none => env.mainModule
      if (`Research).isPrefixOf moduleName then
        logInfo m!"THEOREM|{moduleName}|{name}"

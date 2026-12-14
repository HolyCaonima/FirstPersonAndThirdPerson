import Lean
import Perspective

/-! Run from the repository root after building. Check the imported declarations
by module of origin, including generated declarations outside the namespace. -/

open Lean

run_cmd do
  let env ← getEnv
  let root : System.FilePath := "Perspective"
  for path in ← root.walkDir do
    if path.extension == some "lean" then
      let mod := (String.intercalate "." (path.withExtension "").components).toName
      unless (env.getModuleIdx? mod).isSome do
        throwError "Unverified file {path}. Import {mod} from Perspective.lean."
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Perspective).isPrefixOf mod then
      for name in data.constNames do
        count := count + 1
        for ax in ← collectAxioms name do
          unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
            throwError "{name} depends on disallowed axiom {ax}"
          used := used.insert ax
  if count == 0 then throwError "No declarations audited"
  logInfo m!"Audited {count} declarations including generated code. Axioms used: {used.toList}"

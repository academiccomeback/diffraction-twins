import Diffraction
import Lean.Util.CollectAxioms

/-! Traverse the modules actually imported from this project. Audit every
theorem, including private proofs. The printed index is limited to public
declarations and omits Lean's generated internal names. The audit is an
additional check, never an input to a proof. -/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut rows : Array String := #[]
  let mut modules : Array String := #[]
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for m in env.header.modules, data in env.header.moduleData do
    unless m.module.getRoot == `Diffraction do continue
    modules := modules.push m.module.toString
    for c in data.constants do
      if let .axiomInfo _ := c then
        throwError "axiom declaration in the project: {c.name}"
      unless c.isTheorem do continue
      let ax ← collectAxioms c.name
      for a in ax do
        unless allowed.contains a do throwError "{c.name} depends on {a}"
      if c.name.getRoot == `Diffraction && !c.name.isInternalDetail && !c.name.toString.endsWith ".eq_def" then
        let deps := (ax.map (·.toString)).qsort (· < ·)
        rows := rows.push (m.module.toString ++ "\t" ++ c.name.toString ++ "\t" ++
          (if deps.isEmpty then "-" else String.intercalate "," deps.toList))
  for m in modules.qsort (· < ·) do IO.println ("module\t" ++ m)
  for r in rows.qsort (· < ·) do IO.println ("theorem\t" ++ r)

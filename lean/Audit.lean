import ATG
import Lean.Util.CollectAxioms

/-! Follow every theorem in every project module through the full
closure of its logical dependencies. Reject all axioms outside the standard trio. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut names := #[]
  let mut files := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`ATG).isPrefixOf mod then
      files := files + 1
      for info in data.constants do
        if info.isTheorem then names := names.push info.name
  if names.isEmpty then throwError "No project declarations imported"
  let (_, result) := ((names.forM CollectAxioms.collect).run env).run {}
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for a in result.axioms do
    unless allowed.contains a do throwError "Unexpected axiom {a}"
  logInfo m!"Checked {files} modules, {names.size} theorems (including generated ones). Axioms {result.axioms}"

#print axioms ATG.Triangle.optimal
#print axioms ATG.Tree.descent
#print axioms ATG.Triangle.restrictedBounds
#print axioms ATG.Periods.prescribe
#print axioms ATG.Periods.sixEquations
#print axioms ATG.Periods.minimal
#print axioms ATG.Periods.Lattices.scalar

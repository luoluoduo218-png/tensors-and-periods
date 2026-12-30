import Rings
import Lean
open Lean Lean.Elab.Command
set_option autoImplicit false
namespace Fresh
def localDecl (env : Environment) (n : Name) : Bool := Id.run do
  let some i := env.getModuleIdxFor? n | return false
  let m := env.header.moduleNames[i.toNat]!
  return [`ATG,`Slots,`Pad,`CycleInputs,`Axis,`Conv,`Trace,`Ring,`Phase,`Places,`Rings].any (·.isPrefixOf m)

def args : Expr → List (Name × Expr)
  | .forallE n t v _ => (n,t) :: args v
  | _ => []

/-- Traverse project terms, also following every inductive constructor.
Imported Mathlib cannot import downstream declarations from this project. -/
def walk (env : Environment) (start : Array Name) : CommandElabM NameSet := do
  let mut seen : NameSet := {}
  let mut queue := start
  for _ in [:8000] do
    if queue.isEmpty then return seen
    let mut next := #[]
    let mut seenNext : NameSet := {}
    for n in queue do
      if !localDecl env n || seen.contains n then continue
      let some v := env.find? n | throwError "missing {n}"
      seen := seen.insert n
      let mut children := v.type.getUsedConstants
      match v with
      | .inductInfo i => children := children ++ i.ctors.toArray
      | .axiomInfo _ => throwError "local axiom {n}"
      | _ => if let some b := v.value? then children := children ++ b.getUsedConstants
      for q in children do
        if localDecl env q && !seen.contains q && !seenNext.contains q then
          seenNext := seenNext.insert q
          next := next.push q
    queue := next
  throwError "traversal not finished"

def guardInputs (env : Environment) (n : Name) : CommandElabM Unit := do
  let item ← getConstInfo n
  let pars := args item.type
  let heads := pars.map fun (k,e) => s!"{k}:{e.getAppFn.constName?.getD .anonymous}"
  let seed := pars.foldl (fun a p => a ++ p.2.getUsedConstants) #[]
  let xs ← walk env seed
  let ban := [`RingPaper.Manuscript,`RingPaper.Renumber.OrderedManuscript,
    `RingPaper.onZeros,`RingPaper.T,`RingPaper.polar,`RingPaper.path,`RingPaper.equation_two,
    `RingPaper.Difference.all_boxes,`RingPaper.formula13,`RingPaper.Isolate.wave_trace,
    `RingPaper.Phase.angle,`RingPaper.Phase.mat,`RimEuler.Cells.Formula,`ATG.Cycle.Fine.Analytic.traceSum,
    `Quantitative.EulerData,`ATG.Cycle.Fine.Analytic.Padding]
  for t in ban do
    unless (env.find? t).isSome do throwError "bad test target {t}"
    if xs.contains t then throwError "answer or derived input {n} {t}"
  if n != `RingPaper.Isolate.period_jump then
   for t in [`SlotBridge.Covers,`SlotBridge.Orbit.bookContact,`SlotBridge.Original,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.Models.Continuation] do
    unless xs.contains t do throwError "omission {n} {t}"
  let names := (xs.toList.map Name.toString).mergeSort
  logInfo m!"ARGS {n} {String.intercalate " " heads}"
  logInfo m!"CLOSURE {n} {String.intercalate " " names}"

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for n in [`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`ATG.Cycle.Fine.Fields.ZeroCount,`ATG.Cycle.Fine.Length,`ATG.Cycle.Fine.PrimeChart,`RimEuler.Cells.Diagram,`RimEuler.Cells.Divisor,`SlotBridge.Original,`SlotBridge.Covers,`Quantitative.Room,`RingPaper.FrameInput,`RingPaper.OldTypes,`RingPaper.Isolate.Source] do
    let fields := getStructureFields env n
    if fields.isEmpty then throwError "empty record {n}"
    logInfo m!"FIELDS {n} {String.intercalate " " (fields.toList.map Name.toString)}"
  for n in [`RingPaper.equation_two,`RingPaper.equation_two_by_cone,`RingPaper.arithmetic_two,`RingPaper.triangle_two,`RingPaper.Review.audited,`RingPaper.subtractive,`RingPaper.Difference.all_boxes,`RingPaper.Renumber.cycle_in_order,`RingPaper.Renumber.cycle_in_order_by_cone,`RingPaper.Renumber.arithmetic_in_order,`RingPaper.Renumber.level_in_order,`RingPaper.levels,`RingPaper.levels_by_types,`RingPaper.equation_one,`RingPaper.triangle_expansion,`RingPaper.formula12,`RingPaper.submultiplicative,`RingPaper.formula13,`RingPaper.determinant,`RingPaper.real_roots,`RingPaper.even_length,`RingPaper.odd_length,`RingPaper.even_bounds,`RingPaper.Isolate.example_value,`RingPaper.Isolate.table_even,`RingPaper.Isolate.table_odd,`RingPaper.Isolate.period_jump,`RingPaper.Isolate.distinct,`RingPaper.Isolate.angle_jump,`RingPaper.Isolate.row3,`RingPaper.Isolate.row4,`RingPaper.Isolate.row5,`RingPaper.Isolate.row6,`RingPaper.Isolate.witnesses] do
    guardInputs env n
  let main ← walk env #[`RingPaper.Review.audited]
  for n in [`RingPaper.equation_two,`SlotBridge.Orbit.bookRate_eq,`ATG.Cycle.Fine.fine,
      `Quantitative.direct,`RingPaper.Review.forest_iff,`RingPaper.Review.deletion_iff,
      `RingPaper.Review.count_iff] do
    unless main.contains n do throwError "required proof not used {n}"
  for n in [`RingPaper.formula13,`RingPaper.real_roots,`RingPaper.Isolate.witnesses,
      `RingPaper.Difference.all_boxes,`RingPaper.levels_by_types,`RingPaper.Review.slot_iff] do
    if main.contains n then throwError "unexpected direction {n}"
  logInfo "PASS audited dependencies"

end Fresh
#print ATG.Cycle.Fine.Fields.Models
#print ATG.Cycle.Fine.Fields.Models.Continuation
#print ATG.Cycle.Fine.Fields.ZeroCount
#print ATG.Cycle.Fine.Length
#print ATG.Cycle.Fine.PrimeChart
#print RimEuler.Cells.Diagram
#print RimEuler.Cells.Divisor
#print SlotBridge.Original
#print SlotBridge.Covers
#print Quantitative.Room
#print RingPaper.FrameInput
#print RingPaper.OldTypes
#print RingPaper.Isolate.Source
#check @RingPaper.equation_two
#print axioms RingPaper.equation_two
#check @RingPaper.equation_two_by_cone
#print axioms RingPaper.equation_two_by_cone
#check @RingPaper.arithmetic_two
#print axioms RingPaper.arithmetic_two
#check @RingPaper.triangle_two
#print axioms RingPaper.triangle_two
#check @RingPaper.Review.audited
#print axioms RingPaper.Review.audited
#check @RingPaper.subtractive
#print axioms RingPaper.subtractive
#check @RingPaper.Difference.all_boxes
#print axioms RingPaper.Difference.all_boxes
#check @RingPaper.Renumber.cycle_in_order
#print axioms RingPaper.Renumber.cycle_in_order
#check @RingPaper.Renumber.cycle_in_order_by_cone
#print axioms RingPaper.Renumber.cycle_in_order_by_cone
#check @RingPaper.Renumber.arithmetic_in_order
#print axioms RingPaper.Renumber.arithmetic_in_order
#check @RingPaper.Renumber.level_in_order
#print axioms RingPaper.Renumber.level_in_order
#check @RingPaper.levels
#print axioms RingPaper.levels
#check @RingPaper.levels_by_types
#print axioms RingPaper.levels_by_types
#check @RingPaper.equation_one
#print axioms RingPaper.equation_one
#check @RingPaper.triangle_expansion
#print axioms RingPaper.triangle_expansion
#check @RingPaper.formula12
#print axioms RingPaper.formula12
#check @RingPaper.submultiplicative
#print axioms RingPaper.submultiplicative
#check @RingPaper.formula13
#print axioms RingPaper.formula13
#check @RingPaper.determinant
#print axioms RingPaper.determinant
#check @RingPaper.real_roots
#print axioms RingPaper.real_roots
#check @RingPaper.even_length
#print axioms RingPaper.even_length
#check @RingPaper.odd_length
#print axioms RingPaper.odd_length
#check @RingPaper.even_bounds
#print axioms RingPaper.even_bounds
#check @RingPaper.Isolate.example_value
#print axioms RingPaper.Isolate.example_value
#check @RingPaper.Isolate.table_even
#print axioms RingPaper.Isolate.table_even
#check @RingPaper.Isolate.table_odd
#print axioms RingPaper.Isolate.table_odd
#check @RingPaper.Isolate.period_jump
#print axioms RingPaper.Isolate.period_jump
#check @RingPaper.Isolate.distinct
#print axioms RingPaper.Isolate.distinct
#check @RingPaper.Isolate.angle_jump
#print axioms RingPaper.Isolate.angle_jump
#check @RingPaper.Isolate.row3
#print axioms RingPaper.Isolate.row3
#check @RingPaper.Isolate.row4
#print axioms RingPaper.Isolate.row4
#check @RingPaper.Isolate.row5
#print axioms RingPaper.Isolate.row5
#check @RingPaper.Isolate.row6
#print axioms RingPaper.Isolate.row6
#check @RingPaper.Isolate.witnesses
#print axioms RingPaper.Isolate.witnesses
#print RingPaper.Review.audited
#print RingPaper.equation_two
#print RingPaper.equation_two_by_cone
#print SlotBridge.Orbit.bookRate
#print SlotBridge.Orbit.bookContact
#print SlotBridge.PaidContact
#print axioms SlotBridge.Orbit.bookRate_eq
#print axioms RingPaper.Collision.witness


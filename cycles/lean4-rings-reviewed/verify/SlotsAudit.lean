import Slots
import Lean.Util.CollectAxioms

/-! Audits the kernel environment after import. The type-only pass starts
from every constant in the theorem signature and unfolds structures
(including their constructors). The proof pass includes proof terms.
The two are deliberately separate. -/
set_option autoImplicit false
open Lean Lean.Elab.Command
open SlotBridge ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields

namespace SlotsAudit
private def premises : Expr → List Expr
  | .forallE _ ty rest _ => ty :: premises rest
  | _ => []

private def inspectOne (target : Name) (header : Bool) (required forbidden : List Name) (inputsOnly : Bool := false) :
    CommandElabM Unit := do
  let env ← getEnv
  let val ← getConstInfo target
  let fields := header && (match val with | .inductInfo _ => true | _ => false)
  let mode := if inputsOnly then "PREMISES" else if fields then "FIELDS" else if header then "TYPE" else "PROOF"
  let work : CollectAxioms.M Unit :=
    if inputsOnly then
      (premises val.type).forM fun e => e.getUsedConstants.forM CollectAxioms.collect
    else if header && !fields then val.type.getUsedConstants.forM CollectAxioms.collect
    else CollectAxioms.collect target
  let (_, out) := (work.run env).run {}
  for a in out.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "{target} unexpected axiom {a}"
  for n in required do
    unless out.visited.contains n do throwError "{mode} {target}: missing {n}"
  for n in forbidden do
    if out.visited.contains n then throwError "{mode} {target}: forbidden dependency {n}"
  logInfo m!"PASS {mode} {target}\n  must use {required}\n  excludes {forbidden}\n  axioms {out.axioms}"

set_option maxHeartbeats 0 in
run_cmd do
  let legacy := [``CohomologyLaws, ``Family.Rules, ``Diagram, ``SlotLaws]
  let downstream := [``artin_cycle, ``cycle_of_separated, ``Fine.formula, ``Fine.fine, ``fromCuts,
    ``cycle_of_volume, ``cycle_of_frame, ``triangle_of_frame]
  let arithmetic := [``EulerInputs, ``Deletion, ``Padding, ``ZeroCount, ``separatedFormula]
  let noMaps := [``WideCube.rise, ``WideCube.slot, ``SlotBridge.Link, ``Link.compare]
  let analytic := [``artin_cycle, ``Models.Analysis, ``Models.Analysis.limit, ``WeilLimit]
  let core := [``SlotBridge.Frame.forest, ``SlotBridge.Frame.rule3, ``SlotBridge.Frame.rule4]
  let path := [``SlotBridge.Frame.path, ``SlotBridge.Frame.pin]
  let guards := [``SlotBridge.Frame.join, ``SlotBridge.Frame.closePair]
  let controls := [``Lines.cube, ``Lines.rational_example]
  let absent := legacy ++ downstream ++ arithmetic ++ controls
  let noLabels := [``SlotBridge.Frame,``Board,``Cube,``SlotBridge.Guards,``Link,``SlotBridge.Canonical]
  let rawSlots := [``Twists.slot,``Twists.cut,``Twists.step,``IsGuard,``Original]
  let transfer := [``Original.frame,``Original.forest,``Original.rule3,``Original.rule4,
    ``Board.of_guard,``Board.reindex,``Match.align]
  inspectOne ``Original true [``Twists.slot,``Twists.cut,``Twists.step,``IsGuard,``Piece.Forest,``Covers]
    (absent ++ noMaps ++ noLabels ++ [``Original.frame])
  inspectOne ``Board.reindex false [``Twists.slot,``Match.cut,``Match.shift_comm,``cone_square,``Board.step]
    (absent ++ noMaps ++ [``Original,``SlotBridge.Frame,``Cube.Upper,``Inertia])
  inspectOne ``Original.frame false (rawSlots ++ transfer.tail)
    (absent ++ noMaps ++ [``Cube.Upper,``Inertia,``Volume])
  inspectOne ``SlotBridge.canonical false [``Board.compareSlot_top,``Board.compareSlot_natural,
    ``Board.reindex_top,``Board.reindex_up,``Link.compare,``Twists.enter]
    (absent ++ [``Original,``SlotBridge.Frame,``Inertia,``Volume])
  inspectOne ``Volume true [``Inertia,``SlotBridge.Frame,``Guards,``Covers,``Piece.Forest]
    (absent ++ noMaps ++ [``Volume.laws])
  inspectOne ``Raw true [``Mix.Single, ``CochainComplex.mappingCone]
    (absent ++ noMaps ++ [``Complexes,``Raw.inject,``Volume])
  inspectOne ``Raw.inject false [``Raw.single,``Mix.one,``Mix.between,``mono_of_cone]
    (absent ++ noMaps ++ [``Complexes,``Volume])
  inspectOne ``Link.compare false [``coneIso,``cone_exact,``cone_epi,``Cube.upper_total,
    ``WideCube.nextIso,``Link.Comparison.rise,``Link.Comparison.natural]
    (absent ++ [``mono_of_cone,``SlotBridge.Frame,``Complexes,``Volume])
  inspectOne ``Board.translate false [``compare_change,``Change.entry,``Complexes.mapped]
    (absent ++ [``SlotBridge.Frame,``Volume])
  inspectOne ``SlotBridge.Frame.path false [``Link.rise_mono_clean,``Link.rise_mono,``mono_of_cone,
    ``overlap_zero,``rise_used,``SlotBridge.Frame.forest,``path_forest,``path_nodup]
    (absent ++ [``SlotBridge.Frame.rule3,``SlotBridge.Frame.rule4])
  inspectOne ``SlotBridge.Frame.pin false [``Link.rise_mono,``mono_of_cone,
    ``SlotBridge.Frame.forest,``pin_forest,``end_nodup]
    (absent ++ [``SlotBridge.Frame.rule3,``SlotBridge.Frame.rule4])
  inspectOne ``SlotBridge.Frame.join false [``Link.rise_zero_iff,``SlotBridge.Frame.rule4,``join_config,``join_nodup]
    (absent ++ [``SlotBridge.Frame.rule3,``SlotBridge.Frame.forest,``mono_of_cone])
  inspectOne ``SlotBridge.Frame.closePair false [``Link.rise_zero_iff,``SlotBridge.Frame.rule3,
    ``close_config,``SlotBridge.covers,``Orbit.full_sum,``fee_witness,``end_pair,``close_nodup]
    (absent ++ [``SlotBridge.Frame.rule4,``SlotBridge.Frame.forest,``mono_of_cone])
  inspectOne ``Nested.short_exact false [``Nested.into,``Nested.onto,
    ``CategoryTheory.ShortComplex.exact_of_f_is_kernel,
    ``CategoryTheory.ShortComplex.exact_of_g_is_cokernel]
    (absent ++ noMaps ++ noLabels ++ [``Length,``Original,``Volume])
  inspectOne ``Propagation.inclusion false [``Propagation.guard_le,``Propagation.contains,
    ``Square.contain,``WideCube.square_vanish]
    (absent ++ [``Length,``Original,``SlotBridge.Frame,``Volume,``Diagram.pin_le,``Link.compare])
  inspectOne ``Propagation.result false [``Propagation.inclusion,``Nested.short_exact,
    ``Propagation.push_kernel,``Propagation.push_top,``Board.compareSlot_top,``Link.compare]
    (absent ++ [``Original,``SlotBridge.Frame,``Volume,``Diagram.pin_le,``Volume.exact_defect,
      ``SlotBridge.Frame.path,``SlotBridge.Frame.pin,``Link.rise_mono])
  inspectOne ``first_gap true (rawSlots ++ [``Raw,``Inertia,``Allowance,``Chain])
    (absent ++ noMaps ++ noLabels ++ [``Volume.laws,``EulerInputs.deletion]) true
  inspectOne ``first_gap false (transfer ++ [``SlotBridge.canonical,``all_effective,``Propagation.result,``Nested.short_exact] ++ path ++ guards ++ core ++ [``widen_without_euler,``Raw.inject,
    ``Link.compare,``absoluteLabels,``Atlas.pays,``Link.rise_mono_clean])
    (absent ++ [``Volume.laws,``EulerInputs.deletion,``Volume.exact_defect,``Volume.two_terms])
  inspectOne ``SlotBridge.Frame.forest_comparison false [``SlotBridge.Frame.forest,
    ``Link.project_iff,``Truncate.left_quasi,``Truncate.right_quasi_iff]
    (absent ++ [``SlotBridge.Frame.rule3,``SlotBridge.Frame.rule4])
  inspectOne ``SlotBridge.Frame.closed_comparison_iff false [``SlotBridge.Frame.closed_range,
    ``SlotBridge.Frame.closure_criterion,``Link.obstruction_iff,``Link.project_iff]
    (absent ++ [``SlotBridge.Frame.rule3,``SlotBridge.Frame.rule4,``SlotBridge.Frame.pin])
  inspectOne ``Volume.laws false (path ++ guards ++ core ++ [``wide_of_reserve,``upper_of_reserve,``Link.compare])
    (downstream ++ controls ++ [``Diagram.defect,``Volume.exact_defect])
  inspectOne ``SlotBridge.Frame.branch_negative false [``obstruction,``branchKernel,``Link.kernelIso,``SlotBridge.Frame.forest]
    (absent ++ [``SlotBridge.Frame.rule3,``SlotBridge.Frame.rule4,``SlotBridge.Frame.pin])
  inspectOne ``Volume.exact_defect false [``Volume.identifies,``SlotBridge.Frame.branch_negative,
    ``Diagram.defect,``Volume.laws] (downstream ++ controls)
  inspectOne ``Volume.two_terms false [``Propagation.result,``Volume.exact_defect,
    ``Volume.identifies,``Board.reindex,``Length.nn] (downstream ++ controls)
  inspectOne ``Lines.rational_example false [``Lines.negativeIso,``obstruction,``Lines.all_mono]
    (legacy ++ downstream ++ arithmetic ++ [``SlotBridge.Frame,``Link.compare])
  let inputs := [``Raw,``Original,``Inertia,``EulerInputs,``ZeroCount,``Models.Continuation,
    ``separatedFormula,``Padding]
  for t in [``cycle_of_frame,``triangle_of_frame] do
    inspectOne t true inputs (legacy ++ downstream ++ analytic ++ controls ++ noMaps ++ noLabels ++
      [``Volume.laws,``Deletion,``Link.rise_mono,``Link.rise_zero_iff])
    inspectOne t false (inputs ++ transfer ++ core ++ path ++ guards ++ [``Raw.inject,``Volume.laws,
      ``EulerInputs.deletion,``cycle_of_separated,``fromCuts,``Fine.fine,``Fine.formula,
      ``Link.compare,``restricted_pair,``Link.rise_zero_iff,``Link.rise_mono])
      (analytic ++ controls ++ [``Diagram.defect,``Volume.exact_defect,``Volume.two_terms])

end SlotsAudit

#print axioms first_gap
#print axioms Propagation.result
#print axioms Propagation.exact_sequence
#print axioms Volume.two_terms
#print axioms SlotBridge.Canonical.unique
#print axioms Board.reindex_top
#print axioms Board.compareSlot_natural
#print axioms Original.frame
#print axioms Mask.natural
#print axioms Link.project_natural
#print axioms Link.project_change
#print axioms SlotBridge.Frame.forest_comparison
#print axioms SlotBridge.Frame.closed_comparison_iff
#print axioms Mask.directSum
#print axioms Mask.deletion
#print axioms Mask.internal
#print axioms Mask.no_other
#print axioms Mask.pair
#print axioms Board.summand_exact
#print axioms Link.Comparison.unique
#print axioms Link.reorder_top
#print axioms Board.translate
#print axioms SlotBridge.Frame.marked_range
#print axioms SlotBridge.Frame.closed_range
#print axioms SlotBridge.Frame.closure_criterion
#print axioms Volume.common_widening
#print axioms Volume.exact_defect
#print axioms Lines.rational_example
#print axioms cycle_of_frame
#print axioms triangle_of_frame

#check @first_gap
#check @SlotBridge.canonical
#check @SlotBridge.Canonical.unique
#check @Board.compareSlot_natural
#check @Original.frame
#check @SlotBridge.Frame.forest_comparison
#check @SlotBridge.Frame.closed_comparison_iff
#check @Board.iso
#check @Board.natural
#check @Raw.inject
#check @Volume.laws
#check @SlotBridge.Frame.closure_criterion
#check @Volume.exact_defect
#check @Propagation.result
#check @Volume.two_terms
#check @cycle_of_frame
#check @triangle_of_frame

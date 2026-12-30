import Axis
import Lean.Util.CollectAxioms
open Quantitative

/-! Audits the kernel environment after import. The type-only pass starts
from every constant in the theorem signature and unfolds structures
(including their constructors). The proof pass includes proof terms.
The two are deliberately separate. -/
set_option autoImplicit false
open Lean Lean.Elab.Command
open SlotBridge ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields

namespace CellAudit
private def premises : Expr → List Expr
  | .forallE _ ty rest _ => ty :: premises rest
  | _ => []

private def spine (name : Name) (expected : List Name) : CommandElabM Unit := do
  let val ← getConstInfo name
  let heads := (premises val.type).map fun t =>
    if t.isSort then `sort else if t.isForall then `arrow else t.getAppFn.constName?.getD .anonymous
  unless heads == expected do throwError "{name}: binder heads changed {heads}"
  logInfo m!"PASS SPINE {name}\n  all binders {heads}"

private def inspectOne (target : Name) (header : Bool) (required forbidden : List Name) (inputsOnly : Bool := false) :
    CommandElabM Unit := do
  let env ← getEnv
  let val ← getConstInfo target
  let fields := header && (match val with | .inductInfo _ => true | _ => false)
  let mode := if inputsOnly then "PREMISES" else if fields then "FIELDS" else if header then "TYPE" else if (match val with | .thmInfo _ => true | _ => false) then "PROOF" else "BODY"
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

open RimEuler

set_option maxHeartbeats 0 in
run_cmd do
  let tests := [``Cells.Test.reverse,``Cells.Test.equivalence,``Cells.Test.build,``Cells.Test.exampleDiagram,
    ``Cells.Test.value,``Cells.Test.arbitrary,``Cells.Test.signs,``Cells.Test.overlap_diagonal,
    ``Graded.realize,``AllPairs.active_of_print,``AllPairs.active_iff,``AllPairs.Diagnostic.sample,
    ``AllPairs.Diagnostic.predict,``RimEuler.Vector.constant]
  let answer := [``traceSum,``Cells.traceTerm,``Cells.Formula,``Cells.printed,``Cells.cones,
    ``Cells.cycle,``Cells.arithmetic,``Cells.corollary,``Cells.cycle_by_cone,``Cells.normalized_cycle,
    ``AllPairs.printed,``AllPairs.all_cycle,``cycle_book,``cycle_of_volume,``cycle_of_frame,
    ``cycle_of_separated,``fromCuts,``cycle_volumeI,``artin_cycle,``Fine.formula]
  let old := [``CohomologyLaws,``Deletion,``EulerInputs,``EulerData,``Padding]
  let guards := [``SlotBridge.Frame,``SlotBridge.Volume,``Original,``first_gap,``Volume.laws]
  let high := [``Cells.WideLaw,``AllPairs.WideRule,``Inertia,``Cells.UnitObject]
  let analytic := [``Book2283,``Corollary65,``VolumeI,``Artin65,``ZeroCount,``Count,``Control,``Jet,
    ``WeilLimit,``separatedFormula,``Cells.uniform_small,``AllPairs.uniform_small,``squeeze_bound]
  let inputs := [``Cells.EffectiveLaw,``Cells.ForestLaw,``Cells.SlotLaw]
  let charts := [``AllPairs.ForestTheorem,``AllPairs.EffectiveTheorem,``AllPairs.ActiveTheorem,
    ``AllPairs.ForestRR,``AllPairs.DeletionRR,``AllPairs.ActiveForests,``AllPairs.Sources]
  let reduced := [``χ,``intrinsic,``Cells.chi,``Cells.remainder,``AllPairs.core,``AllPairs.atAll]
  let forbidden := tests ++ answer ++ guards ++ analytic
  let no := forbidden ++ high ++ old
  let noAux := no ++ charts ++ reduced
  let raw := [``Cells.Diagram,``Cells.Divisor,``Cells.LEq,``Cells.Single,``CochainComplex,``Hfun,
    ``CategoryTheory.Abelian,``ATG.Cycle.Fine.Length,``CochainComplex.mappingCone]
  let cells := [``Cells.indicator,``Cells.Cell,``Cells.poles,``Submodule.span,``Set.Ico]
  let costs := [``Cells.widthsOf,``Cells.fees,``Cells.mass,``AllPairs.placeWeight,``AllPairs.ordered,
    ``Paper.mu,``Paper.nu,``MeasureTheory.integral]
  let poly := costs ++ [``Cells.graph,``Cells.poly,``Cells.energy,``Graph.sum,``Graph.matchings,
    ``AllPairs.key,``Paper.transform,``Paper.cost,``SimpleGraph.IsAcyclic,``SimpleGraph.Walk.IsCycle]
  -- The actual diagram has no numerical answer, spectrum, or matching function.
  inspectOne ``Cells.Diagram true (cells ++ raw ++ [``AllPairs.Label,``Signed])
    (noAux ++ inputs ++ [``Spectrum,``Graph.sum,``Cells.mass,``Cells.lambda,``Cells.finiteH])
  inspectOne ``Cells.base false (raw ++ [``AllPairs.System,``Cells.embedPlaces,``Cells.embed_order,``Cells.embed_single])
    (noAux ++ inputs ++ [``Cells.lambda,``Cells.widthsOf,``Cells.chi])
  inspectOne ``Cells.lambda false (raw ++ [``Cells.reference,``Cells.arch,``Cells.finiteH,``ATG.Cycle.Fine.Level.unit])
    (noAux ++ inputs ++ [``Spectrum,``Cells.poly,``Cells.mass])
  inspectOne ``Cells.UnitObject false (raw ++ [``Cells.reference,``Cells.arch])
    (forbidden ++ old ++ charts ++ reduced ++ inputs ++ [``Cells.lambda,``Spectrum,``Cells.WideLaw])
  inspectOne ``Cells.WideLaw false (raw ++ costs ++ [``Allowance,``Cells.Divisor.profile])
    (forbidden ++ old ++ charts ++ reduced ++ inputs ++ [``Cells.lambda,``Cells.poly,``Cells.UnitObject])
  inspectOne ``Cells.unchanged false [``Cells.Divisor.pole,``Cells.Divisor.profile,``AllPairs.key]
    (noAux ++ inputs ++ [``Spectrum,``Cells.mass])
  inspectOne ``Cells.ForestLaw false (raw ++ cells ++ poly ++ [``Cells.lambda,``Cells.termAt,``HasSum])
    (noAux ++ [``Cells.EffectiveLaw,``Cells.SlotLaw,``Cells.circle,``Cells.Erasable])
  inspectOne ``Cells.EffectiveLaw false (raw ++ cells ++ poly ++ [``Cells.lambda,``Cells.Erasable,
    ``Cells.termAt,``HasSum,``SimpleGraph.induce,``Cells.Effective,``Cells.increase])
    (noAux ++ [``Cells.ForestLaw,``Cells.SlotLaw,``Cells.circle,``Cells.slot])
  inspectOne ``Cells.SlotLaw false (raw ++ cells ++ poly ++ [``Cells.slot,``Cells.unchanged,``FiniteH,
    ``signedLength,``Cells.Erasable,``Cells.Effective,``HasSum,``SimpleGraph.induce])
    (noAux ++ [``Cells.lambda,``Cells.ForestLaw,``Cells.EffectiveLaw,``Cells.circle,``Cells.termAt])
  inspectOne ``Cells.circle false [``Spectrum.fourier,``Cells.Divisor.profile,``AllPairs.Label]
    (noAux ++ inputs ++ [``Cells.mass,``Cells.poly,``Cells.lambda])
  let signed := [``Cells.signed_delta,``Cells.effective_value,``Cells.split,``Cells.twice,``Cells.erased,
    ``Cells.mass_sub,``Cells.mass_add,``Cells.regular]
  let cone := [``Cells.actual_slot,``Cells.star_difference,``Cells.star_unit,``Cells.star_frozen,
    ``Cells.derivative,``Cells.slot_sum,``mono_of_cone,``boundary,``component,``complete_sum,``Graph.difference]
  let positive := [``Cells.ForestLaw,``Cells.EffectiveLaw,``Cells.circle]
  let byCone := [``Cells.ForestLaw,``Cells.SlotLaw,``Cells.circle]
  let noPrint := [``Cells.EffectiveLaw,``Cells.signed_delta]
  let noCone := [``Cells.SlotLaw,``Cells.from_slot,``Cells.actual_slot]
  let root := [``Cells.third,``Cells.base_effective,``Cells.base_forest,``Cells.from_mass,``Cells.from_increase,
    ``Cells.embed_single,``Cells.reference_length,``AllPairs.third,``AllPairs.from_print,
    ``AllPairs.as_width,``AllPairs.as_unary,``AllPairs.as_forest,``AllPairs.independent,``AllPairs.signed]
  inspectOne ``Cells.slot_sum true (raw ++ [``Cells.slot,``FiniteH]) (noAux ++ inputs) true
  inspectOne ``Cells.actual_slot true [``Cells.ForestLaw,``Cells.SlotLaw,``Cells.Erasable,``Cells.Effective]
    (noAux ++ noPrint) true
  inspectOne ``Cells.from_slot true [``Cells.ForestLaw,``Cells.SlotLaw] (noAux ++ noPrint) true
  inspectOne ``Cells.signed_delta true [``Cells.EffectiveLaw,``Cells.Erasable]
    (noAux ++ noCone ++ [``Cells.ForestLaw]) true
  inspectOne ``Cells.equation_four true [``Cells.EffectiveLaw,``Cells.circle]
    (noAux ++ noCone ++ [``Cells.ForestLaw]) true
  inspectOne ``Cells.original_width true [``Cells.EffectiveLaw,``Cells.circle]
    (noAux ++ noCone ++ [``Cells.ForestLaw]) true
  inspectOne ``Cells.forest_zero true [``Cells.ForestLaw,``Cells.circle] (noAux ++ noCone ++ noPrint) true
  for n in [``Cells.third,``Cells.three_fields,``Cells.arithmetic_data] do
    inspectOne n true positive (noAux ++ noCone) true
  for n in [``Cells.third_by_cone,``Cells.arithmetic_cone,``Cells.cone_four] do
    inspectOne n true byCone (noAux ++ noPrint) true
  -- The role of each source is checked separately, including its transitive closure.
  inspectOne ``Cells.mass_time false [``Cells.mass,``Real.volume_real_Ico,``MeasureTheory.integral_indicator]
    (no ++ inputs)
  inspectOne ``Cells.mass_interval false [``Cells.mass_time,``IsGalois.card_aut_eq_finrank] (no ++ inputs)
  inspectOne ``Cells.tables false [``Cells.regular,``Cells.simultaneous,``Cells.split_parts,``above]
    (no ++ inputs)
  inspectOne ``Cells.slot_sum false [``mono_of_cone,``cone_difference,``boundary,``complete_sum,``Cells.slot_support]
    (no ++ inputs ++ charts)
  inspectOne ``Cells.actual_slot false cone (no ++ noPrint ++ charts)
  inspectOne ``Cells.from_slot false cone (no ++ charts ++ [``Cells.effective_value,``Cells.signed_delta])
  inspectOne ``Cells.equation_four false (signed ++ [``Graph.subcriterion,``Cells.breaks_at,``deleted_forest])
    (no ++ charts ++ noCone ++ [``Cells.ForestLaw])
  inspectOne ``Cells.different_tables false (signed ++ [``Cells.equation_four,``Cells.from_mass]) (no ++ noCone)
  inspectOne ``Cells.compressed false (signed ++ [``Cells.invariant,``Cells.derivative,``Cells.keep_profiles,
    ``Cells.poly_keep,``Cells.widths_keep]) (no ++ noCone ++ [``Cells.ForestLaw])
  inspectOne ``Cells.original_width false (signed ++ [``Cells.compressed,``AllPairs.original_width,
    ``Cells.base_effective,``Cells.widths_table,``Cells.widths_keep,``Cells.from_mass])
    (no ++ noCone ++ [``Cells.ForestLaw,``AllPairs.ForestTheorem,``AllPairs.ForestRR])
  inspectOne ``Cells.forest_zero false [``Cells.broken,``AllPairs.missing,``forest_of_miss,``Graph.leaf_acyclic]
    (no ++ noPrint ++ noCone ++ charts)
  inspectOne ``Cells.third false root (forbidden ++ noCone ++ high)
  inspectOne ``Cells.three_fields false (root ++ signed ++ [``Cells.original_width,``Cells.equation_four,
    ``Cells.forest_zero]) (forbidden ++ noCone ++ high)
  inspectOne ``Cells.third_by_cone false (root ++ cone ++ [``Cells.from_slot]) (forbidden ++ high)
  inspectOne ``Cells.cone_four false (cone ++ signed) (no ++ charts)
  inspectOne ``Cells.arithmetic_data false (root ++ [``arch_total]) (forbidden ++ high ++ noCone)
  inspectOne ``Cells.arithmetic_cone false (root ++ cone ++ [``Cells.from_slot,``arch_total]) (forbidden ++ high)
  inspectOne ``Cells.arithmetic_unit false (root ++ [``Cells.normalized,``Cells.UnitObject,``arch_total])
    (forbidden ++ noCone ++ [``Cells.WideLaw,``Inertia])
  inspectOne ``Cells.zero_energy false [``Cells.forest_zero,``field_null,``ZeroCount.energy_converges]
    (answer ++ tests ++ high ++ guards ++ noPrint ++ noCone ++ old)
  inspectOne ``Cells.energy_support false [``field_null,``ZeroCount.energy_converges,``AllPairs.key_injective]
    (answer ++ tests ++ inputs ++ guards ++ old)
  inspectOne ``Cells.trace_absolute false [``ZeroCount.trace_converges,``Paper.transform_eq]
    (tests ++ old ++ guards ++ inputs ++ [``Cells.printed,``cycle_of_volume,``fromCuts])
  inspectOne ``Cells.uniform_small false (root ++ signed ++ [``Cells.base_wide,``Cells.inertia_chart,
    ``Cells.original_width,``Cells.poly_identity,``joint_bound,``squeeze_bound,``bracket])
    (answer ++ tests ++ guards ++ noCone ++ [``separatedFormula,``ZeroCount,``AllPairs.uniform_small])
  let ringInput := [``Cells.WideLaw,``Original,``ZeroCount,``separatedFormula]
  let clean := answer ++ tests ++ old ++ charts ++ reduced ++ [``Cells.uniform_small,``AllPairs.uniform_small]
  inspectOne ``Cells.printed true (positive ++ ringInput ++ [``Book2283]) (clean ++ noCone) true
  inspectOne ``Cells.cones true (byCone ++ ringInput ++ [``Book2283]) (clean ++ noPrint) true
  inspectOne ``Cells.cycle true (positive ++ ringInput ++ [``Book2283]) (clean ++ noCone) true
  inspectOne ``Cells.cycle_by_cone true (byCone ++ ringInput ++ [``Corollary65]) (clean ++ noPrint) true
  inspectOne ``Cells.normalized_cycle true (byCone ++ ringInput ++ [``Cells.UnitObject,``Corollary65])
    (clean ++ noPrint) true
  inspectOne ``Cells.triangle true (ringInput ++ [``Cells.SlotLaw,``Cells.ForestLaw,``Corollary65])
    (clean ++ noPrint ++ [``Cells.circle]) true
  let ring := root ++ signed ++ [``Cells.arithmetic_data,``Cells.poly_identity,``Cells.original_width,
    ``Cells.inertia_chart,``Cells.base_wide,``Rebase.frame,``Rebase.same_cube,``order_free,``cycle_of_volume,
    ``Volume.laws,``Original.frame,``Link.compare,``Link.rise_mono,``Link.rise_zero_iff,``EulerInputs.deletion,
    ``Raw.inject,``Fixed.padding,``book_iff,``fromCuts,``Fine.formula]
  let directRing := tests ++ [``AllPairs.all_cycle,``AllPairs.printed,``Cells.uniform_small,``AllPairs.uniform_small]
  inspectOne ``Cells.printed false ring (directRing ++ noCone)
  inspectOne ``Cells.cones false (ring ++ cone ++ [``Cells.from_slot]) directRing
  inspectOne ``Cells.corollary false (ring ++ [``direct,``at_occurrence,``Corollary65]) (directRing ++ noCone)
  inspectOne ``Cells.cycle false (ring ++ [``Cells.trace_absolute,``ZeroCount.trace_converges]) (directRing ++ noCone)
  inspectOne ``Cells.cycle_by_cone false (ring ++ cone ++ [``direct,``Cells.trace_absolute]) directRing
  inspectOne ``Cells.normalized_cycle false (ring ++ cone ++ [``Cells.normalized,``Cells.cycle_by_cone]) directRing
  inspectOne ``Cells.triangle false (ring ++ cone ++ [``Cells.triangle_support,``Cells.cycle_by_cone]) directRing
  inspectOne ``Cells.Test.arbitrary false [``Cells.Test.build,``Cells.Test.reverse,``Cells.Test.fails,
    ``Cells.Test.deletion,``Cells.Test.slot_law,``Cells.unit_fields,``Graded.total] (answer ++ analytic ++ guards)
  inspectOne ``Cells.Test.overlap_diagonal false (signed ++ [``Cells.Test.cost_overlap,
    ``AllPairs.Diagnostic.after_deleting_either,``Cells.mass_time]) answer
  -- Direct application to the inherited, unshifted complex.
  let noChart := [``Cells.third,``AllPairs.third,``AllPairs.core,``Cells.pinOnly,``Cells.compressed]
  let literal := [``Cells.base_effective,``Cells.base_forest,``Cells.legacy_deletion,``Cells.legacy_forest,
    ``Paper.from_print,``Paper.by_deletion,``Paper.by_change,``Paper.by_missing,``Cells.original_values]
  inspectOne ``Cells.literal true [``Cells.ForestLaw,``Cells.EffectiveLaw]
    (noAux ++ noCone ++ [``Cells.circle]) true
  inspectOne ``Cells.literal_by_cone true [``Cells.ForestLaw,``Cells.SlotLaw]
    (noAux ++ noPrint ++ [``Cells.circle]) true
  inspectOne ``Cells.place_slot false [``Cells.from_increase,``Pin.actual,``Paper.restore,``Cells.slot,``Pin.slot]
    (no ++ inputs ++ charts ++ noChart)
  inspectOne ``Cells.literal false literal (forbidden ++ high ++ noCone ++ noChart)
  inspectOne ``Cells.literal_by_cone false (literal ++ cone ++ [``Cells.from_slot]) (forbidden ++ high ++ noChart)

set_option maxHeartbeats 0 in
run_cmd do
  spine ``RimEuler.Cells.Diagram.mk [`sort,`Group,`Fintype,`Nat,`ATG.Cycle.Fine.Level,`sort,`CategoryTheory.Category,
      `CategoryTheory.Abelian,`ATG.Cycle.Fine.Length,`sort,`CategoryTheory.Category,
      `CategoryTheory.Abelian,`CategoryTheory.Functor,`CategoryTheory.Functor.Full,
      `CategoryTheory.Functor.Faithful,`CategoryTheory.Limits.PreservesFiniteLimits,
      `CategoryTheory.Limits.PreservesFiniteColimits,`arrow,`arrow,`arrow,`arrow,
      `arrow,`arrow,`arrow]
  spine ``RimEuler.Cells.Divisor.mk [`sort,`Group,`Nat,`ATG.Cycle.Fine.Level,`arrow,`arrow]
  spine ``RimEuler.Cells.poles [`sort,`Group,`ATG.Cycle.Fine.Level]
  spine ``RimEuler.Cells.Effective [`sort,`Group,`ATG.Cycle.Fine.Level,`RimEuler.Cells.Pole]
  spine ``RimEuler.Cells.LEq [`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Divisor,
      `RimEuler.Cells.Divisor]
  spine ``RimEuler.Cells.Single [`sort,`Group,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Divisor,
      `RimEuler.Cells.Divisor]
  spine ``RimEuler.Cells.increase [`sort,`Group,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Divisor,`ATG.Cycle.Edge,
      `RimEuler.Cells.Pole]
  spine ``RimEuler.Cells.base [`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Diagram]
  spine ``RimEuler.Cells.chi [`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Diagram,
      `RimEuler.Cells.Divisor]
  spine ``RimEuler.Cells.lambda [`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Diagram]
  spine ``RimEuler.Cells.UnitObject [`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Diagram]
  spine ``RimEuler.Cells.unchanged [`sort,`Group,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Divisor,`ATG.Cycle.Edge,
      `RimEuler.Cells.Divisor]
  spine ``RimEuler.Cells.graph [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Divisor,
      `MeasurableSpace,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.Cells.widthsOf [`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Divisor,
      `MeasurableSpace,`ATG.Cycle.Edge]
  spine ``RimEuler.Cells.poly [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Divisor,
      `MeasurableSpace,`ATG.Cycle.Fine.Analytic.Spectrum,`Finset]
  spine ``RimEuler.Cells.circle [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Divisor,
      `ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.Cells.Erasable [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Divisor,
      `ATG.Cycle.Edge,`MeasurableSpace,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.Cells.ForestLaw [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Diagram,
      `MeasurableSpace,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.Cells.EffectiveLaw [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Diagram,
      `MeasurableSpace,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.Cells.SlotLaw [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Diagram,
      `MeasurableSpace,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.Cells.WideLaw [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.Cells.slot_sum [`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Diagram,
      `RimEuler.Cells.Divisor,`ATG.Cycle.Edge,`RimEuler.Cells.Pole,
      `RimEuler.Cells.Effective,`RimEuler.FiniteH]
  spine ``RimEuler.Cells.actual_slot [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `MeasurableSingletonClass,`RimEuler.Cells.Divisor,`ATG.Cycle.Edge,
      `ATG.Cycle.Fine.Analytic.Spectrum,`RimEuler.Cells.Diagram,`Eq,
      `RimEuler.Cells.ForestLaw,`RimEuler.Cells.SlotLaw,`RimEuler.Cells.Pole,
      `RimEuler.Cells.Effective,`RimEuler.Cells.Erasable]
  spine ``RimEuler.Cells.from_slot [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `MeasurableSingletonClass,`ATG.Cycle.Fine.Analytic.Spectrum,
      `RimEuler.Cells.Diagram,`Eq,`RimEuler.Cells.ForestLaw,`RimEuler.Cells.SlotLaw]
  spine ``RimEuler.Cells.invariant [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Analytic.Spectrum,
      `RimEuler.Cells.EffectiveLaw,`RimEuler.Cells.Divisor,`RimEuler.Cells.Divisor,
      `Eq,`arrow]
  spine ``RimEuler.Cells.signed_delta [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Analytic.Spectrum,
      `RimEuler.Cells.EffectiveLaw,`RimEuler.Cells.Divisor,`ATG.Cycle.Edge,
      `RimEuler.Cells.Pole,`RimEuler.Cells.Erasable]
  spine ``RimEuler.Cells.ignore_poles [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `MeasurableSingletonClass,`RimEuler.Cells.Diagram,
      `ATG.Cycle.Fine.Analytic.Spectrum,`RimEuler.Cells.EffectiveLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle,`RimEuler.Cells.Divisor,`Eq]
  spine ``RimEuler.Cells.compressed [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `MeasurableSingletonClass,`RimEuler.Cells.Diagram,
      `ATG.Cycle.Fine.Analytic.Spectrum,`RimEuler.Cells.EffectiveLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle,`Eq]
  spine ``RimEuler.Cells.equation_four [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `MeasurableSingletonClass,`RimEuler.Cells.Diagram,
      `ATG.Cycle.Fine.Analytic.Spectrum,`RimEuler.Cells.EffectiveLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle,`ATG.Cycle.Edge,
      `RimEuler.Cells.Pole]
  spine ``RimEuler.Cells.forest_zero [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `MeasurableSingletonClass,`RimEuler.Cells.Diagram,
      `ATG.Cycle.Fine.Analytic.Spectrum,`RimEuler.Cells.ForestLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle,`ATG.Cycle.Edge,`Eq]
  spine ``RimEuler.Cells.original_width [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `MeasurableSingletonClass,`RimEuler.Cells.Diagram,
      `ATG.Cycle.Fine.Analytic.Spectrum,`Eq,`RimEuler.Cells.EffectiveLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle]
  spine ``RimEuler.Cells.third [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `MeasurableSingletonClass,`RimEuler.Cells.Diagram,
      `ATG.Cycle.Fine.Analytic.Spectrum,`Eq,`RimEuler.Cells.ForestLaw,
      `RimEuler.Cells.EffectiveLaw,`RimEuler.Cells.Divisor,`RimEuler.Cells.circle]
  spine ``RimEuler.Cells.three_fields [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `MeasurableSingletonClass,`RimEuler.Cells.Diagram,
      `ATG.Cycle.Fine.Analytic.Spectrum,`Eq,`RimEuler.Cells.ForestLaw,
      `RimEuler.Cells.EffectiveLaw,`RimEuler.Cells.Divisor,`RimEuler.Cells.circle]
  spine ``RimEuler.Cells.third_by_cone [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `MeasurableSingletonClass,`RimEuler.Cells.Diagram,
      `ATG.Cycle.Fine.Analytic.Spectrum,`Eq,`RimEuler.Cells.ForestLaw,
      `RimEuler.Cells.SlotLaw,`RimEuler.Cells.Divisor,`RimEuler.Cells.circle]
  spine ``RimEuler.Cells.equally_wide [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `MeasurableSingletonClass,`RimEuler.Cells.Diagram,
      `ATG.Cycle.Fine.Analytic.Spectrum,`Eq,`RimEuler.Cells.EffectiveLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle,`RimEuler.Cells.Divisor,`Eq,
      `Eq]
  spine ``RimEuler.Cells.arithmetic_data [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `RimEuler.Cells.Diagram,`RimEuler.Cells.ForestLaw,
      `RimEuler.Cells.EffectiveLaw,`RimEuler.Cells.Divisor,`RimEuler.Cells.circle]
  spine ``RimEuler.Cells.arithmetic_cone [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `RimEuler.Cells.Diagram,`RimEuler.Cells.ForestLaw,`RimEuler.Cells.SlotLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle]
  spine ``RimEuler.Cells.arithmetic_unit [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `RimEuler.Cells.Diagram,`RimEuler.Cells.ForestLaw,
      `RimEuler.Cells.EffectiveLaw,`RimEuler.Cells.Divisor,`RimEuler.Cells.circle,
      `RimEuler.Cells.UnitObject]
  spine ``RimEuler.Cells.zero_energy [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `RimEuler.Cells.Diagram,`RimEuler.Cells.ForestLaw,`RimEuler.Cells.Divisor,
      `RimEuler.Cells.circle,`ATG.Cycle.Fine.Fields.ZeroCount,`ATG.Cycle.Edge,`Eq]
  spine ``RimEuler.Cells.uniform_small [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `MeasurableSingletonClass,`RimEuler.Cells.Diagram,
      `ATG.Cycle.Fine.Analytic.Spectrum,`Real,`Real,`Quantitative.Book2283,
      `ATG.Cycle.Fine.Analytic.Count,`LT.lt,`LT.lt,`LE.le,`Eq,
      `RimEuler.Cells.WideLaw,`RimEuler.Cells.ForestLaw,
      `RimEuler.Cells.EffectiveLaw]
  spine ``RimEuler.Cells.printed [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.separatedFormula,
      `ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.Cells.WideLaw,
      `RimEuler.Cells.ForestLaw,`RimEuler.Cells.EffectiveLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle,`SlotBridge.Original,
      `Quantitative.Book2283]
  spine ``RimEuler.Cells.cones [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.separatedFormula,
      `ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.Cells.WideLaw,
      `RimEuler.Cells.ForestLaw,`RimEuler.Cells.Divisor,`RimEuler.Cells.circle,
      `SlotBridge.Original,`Quantitative.Book2283,`RimEuler.Cells.SlotLaw]
  spine ``RimEuler.Cells.corollary [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.separatedFormula,
      `ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.Cells.WideLaw,
      `RimEuler.Cells.ForestLaw,`RimEuler.Cells.EffectiveLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle,`SlotBridge.Original,
      `Quantitative.Corollary65]
  spine ``RimEuler.Cells.arithmetic [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.separatedFormula,
      `ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.Cells.WideLaw,
      `RimEuler.Cells.ForestLaw,`RimEuler.Cells.EffectiveLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle,`SlotBridge.Original,
      `Quantitative.Corollary65,`RimEuler.Cells.UnitObject]
  spine ``RimEuler.Cells.by_energy [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.separatedFormula,
      `ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.Cells.WideLaw,
      `RimEuler.Cells.ForestLaw,`RimEuler.Cells.EffectiveLaw,
      `RimEuler.Cells.Divisor,`SlotBridge.Original,`Quantitative.Corollary65,
      `RimEuler.Cells.nullOutside]
  spine ``RimEuler.Cells.finite_sum [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.separatedFormula,
      `ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.Cells.WideLaw,
      `RimEuler.Cells.ForestLaw,`RimEuler.Cells.EffectiveLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle,`SlotBridge.Original,
      `Quantitative.Book2283]
  spine ``RimEuler.Cells.Formula [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`Nat,`RimEuler.Cells.Diagram,
      `RimEuler.Cells.Divisor,`ATG.Cycle.Fine.Fields.Models.Continuation]
  spine ``RimEuler.Cells.cycle [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.separatedFormula,
      `ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.Cells.WideLaw,
      `RimEuler.Cells.ForestLaw,`RimEuler.Cells.Divisor,`RimEuler.Cells.circle,
      `SlotBridge.Original,`Quantitative.Book2283,`RimEuler.Cells.EffectiveLaw]
  spine ``RimEuler.Cells.cycle_by_cone [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.separatedFormula,
      `ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.Cells.WideLaw,
      `RimEuler.Cells.ForestLaw,`RimEuler.Cells.Divisor,`RimEuler.Cells.circle,
      `SlotBridge.Original,`Quantitative.Corollary65,`RimEuler.Cells.SlotLaw]
  spine ``RimEuler.Cells.normalized_cycle [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.separatedFormula,
      `ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.Cells.WideLaw,
      `RimEuler.Cells.ForestLaw,`RimEuler.Cells.Divisor,`RimEuler.Cells.circle,
      `SlotBridge.Original,`Quantitative.Corollary65,`RimEuler.Cells.SlotLaw,
      `RimEuler.Cells.UnitObject]
  spine ``RimEuler.Cells.triangle [`sort,`sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `ATG.Cycle.Fine.Fields.separatedFormula,`ATG.Cycle.Fine.Fields.ZeroCount,
      `RimEuler.Cells.Diagram,`RimEuler.Cells.WideLaw,`RimEuler.Cells.ForestLaw,
      `RimEuler.Cells.Divisor,`SlotBridge.Original,`Quantitative.Corollary65,
      `RimEuler.Cells.SlotLaw]
  spine ``RimEuler.Cells.Test.arbitrary [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`MeasurableSpace,
      `MeasurableSingletonClass,`ATG.Cycle.Fine.Analytic.Spectrum,`Eq,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle,`arrow,`Real]
  spine ``RimEuler.Cells.place_slot [`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`Real,`RimEuler.Cells.Diagram,
      `RimEuler.Div,`RimEuler.AllPairs.Outside,`RimEuler.Pin]
  spine ``RimEuler.Cells.original_values [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`Real,`MeasurableSpace,
      `MeasurableSingletonClass,`ATG.Cycle.Fine.Analytic.Spectrum,`Eq,`RimEuler.Div,
      `Finset]
  spine ``RimEuler.Cells.legacy_forest [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Diagram,
      `MeasurableSpace,`MeasurableSingletonClass,`ATG.Cycle.Fine.Analytic.Spectrum,
      `Eq,`RimEuler.Cells.ForestLaw]
  spine ``RimEuler.Cells.legacy_deletion [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Diagram,
      `MeasurableSpace,`MeasurableSingletonClass,`ATG.Cycle.Fine.Analytic.Spectrum,
      `Eq,`RimEuler.Cells.EffectiveLaw]
  spine ``RimEuler.Cells.literal [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Diagram,
      `MeasurableSpace,`MeasurableSingletonClass,`ATG.Cycle.Fine.Analytic.Spectrum,
      `Eq,`RimEuler.Cells.ForestLaw,`RimEuler.Cells.EffectiveLaw]
  spine ``RimEuler.Cells.literal_by_cone [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,`RimEuler.Cells.Diagram,
      `MeasurableSpace,`MeasurableSingletonClass,`ATG.Cycle.Fine.Analytic.Spectrum,
      `Eq,`RimEuler.Cells.ForestLaw,`RimEuler.Cells.SlotLaw]

end CellAudit

#check @RimEuler.Cells.split
#check @RimEuler.Cells.atom_effective
#check @RimEuler.Cells.regular
#check @RimEuler.Cells.mass_add
#check @RimEuler.Cells.mass_smul
#check @RimEuler.Cells.mass_place
#check @RimEuler.Cells.mass_time
#check @RimEuler.Cells.from_mass
#check @RimEuler.Cells.arch_mass
#check @RimEuler.Cells.reference_eq
#check @RimEuler.Cells.embed_single
#check @RimEuler.Cells.reference_complex
#check @RimEuler.Cells.reference_length
#check @RimEuler.Cells.normalized
#check @RimEuler.Cells.sums
#check @RimEuler.Cells.term_table
#check @RimEuler.Cells.widths_table
#check @RimEuler.Cells.poly_table
#check @RimEuler.Cells.poly_keep
#check @RimEuler.Cells.breaks_at
#check @RimEuler.Cells.broken
#check @RimEuler.Cells.from_increase
#check @RimEuler.Cells.derivative
#check @RimEuler.Cells.slot_sum
#check @RimEuler.Cells.star_difference
#check @RimEuler.Cells.actual_slot
#check @RimEuler.Cells.from_slot
#check @RimEuler.Cells.effective_value
#check @RimEuler.Cells.signed_delta
#check @RimEuler.Cells.invariant
#check @RimEuler.Cells.ignore_poles
#check @RimEuler.Cells.equation_four
#check @RimEuler.Cells.compressed
#check @RimEuler.Cells.base_effective
#check @RimEuler.Cells.base_forest
#check @RimEuler.Cells.original_width
#check @RimEuler.Cells.equally_wide
#check @RimEuler.Cells.forest_zero
#check @RimEuler.Cells.third
#check @RimEuler.Cells.three_fields
#check @RimEuler.Cells.base_wide
#check @RimEuler.Cells.third_by_cone
#check @RimEuler.Cells.cone_four
#check @RimEuler.Cells.poly_identity
#check @RimEuler.Cells.unit_fields
#check @RimEuler.Cells.uniform_small
#check @RimEuler.Cells.mass_archimedean
#check @RimEuler.Cells.mass_finite
#check @RimEuler.Cells.mass_interval
#check @RimEuler.Cells.different_tables
#check @RimEuler.Cells.tables
#check @RimEuler.Cells.simultaneous
#check @RimEuler.Cells.mass_mono
#check @RimEuler.Cells.arithmetic_data
#check @RimEuler.Cells.arithmetic_cone
#check @RimEuler.Cells.arithmetic_unit
#check @RimEuler.Cells.zero_energy
#check @RimEuler.Cells.trace_absolute
#check @RimEuler.Cells.cost_sum
#check @RimEuler.Cells.energy_support
#check @RimEuler.Cells.triangle_support
#check @RimEuler.Cells.printed
#check @RimEuler.Cells.cones
#check @RimEuler.Cells.corollary
#check @RimEuler.Cells.arithmetic
#check @RimEuler.Cells.by_energy
#check @RimEuler.Cells.finite_sum
#check @RimEuler.Cells.cycle
#check @RimEuler.Cells.cycle_by_cone
#check @RimEuler.Cells.normalized_cycle
#check @RimEuler.Cells.triangle
#check @RimEuler.Cells.Test.equivalence
#check @RimEuler.Cells.Test.arbitrary
#check @RimEuler.Cells.Test.cost_overlap
#check @RimEuler.Cells.Test.signs
#check @RimEuler.Cells.Test.overlap_diagonal
#check @RimEuler.Cells.Test.arbitrary_with_anchor
#check @RimEuler.Cells.place_slot
#check @RimEuler.Cells.original_values
#check @RimEuler.Cells.legacy_forest
#check @RimEuler.Cells.legacy_deletion
#check @RimEuler.Cells.literal
#check @RimEuler.Cells.literal_by_cone

#print axioms RimEuler.Cells.actual_slot
#print axioms RimEuler.Cells.three_fields
#print axioms RimEuler.Cells.third_by_cone
#print axioms RimEuler.Cells.arithmetic_unit
#print axioms RimEuler.Cells.printed
#print axioms RimEuler.Cells.cycle_by_cone
#print axioms RimEuler.Cells.normalized_cycle
#print axioms RimEuler.Cells.triangle
#print axioms RimEuler.Cells.Test.arbitrary
#print axioms RimEuler.Cells.literal
#print axioms RimEuler.Cells.literal_by_cone
#print axioms RimEuler.Cells.place_slot

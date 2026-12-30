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

namespace AxisAudit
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
open RimEuler.AllPairs

set_option maxHeartbeats 0 in
run_cmd do
  let diag := [``RimEuler.Vector.constant,``RimEuler.Graded.realize,``active_of_print,``active_iff,
    ``Diagnostic.predict,``Diagnostic.free_constant,``Diagnostic.sample,
    ``Obstruction.node,``Example.succeeds]
  let trace := [``traceSum,``all_cycle,``all_artin,``printed,``cones,``corollary,
    ``with_energy,``cycle_clean,``cycle_print,``cycle_actual,``cycle_book,``cycle_corollary,
    ``cycle_of_volume,``cycle_of_frame,``cycle_of_separated,``Fine.fine,``Fine.formula,
    ``fromCuts,``artin_cycle,``cycle_fixed,``cycle_volumeI]
  let structureInputs := [``CohomologyLaws,``Deletion,``EulerInputs,``EulerData,``Padding]
  let geometry := [``SlotBridge.Frame,``SlotBridge.Volume,``Original,``first_gap,``Volume.laws]
  let analysis := [``separatedFormula,``ZeroCount,``WeilLimit,``Book2283,``Corollary65,
    ``Count,``Control,``Jet,``VolumeI,``Artin65,``second_gap,``rrallow,``uniform_small,``squeeze_bound]
  let blocked := diag ++ trace ++ structureInputs ++ geometry ++ analysis
  let closed := diag ++ trace ++ geometry ++ analysis ++
    [``CohomologyLaws,``Deletion,``EulerInputs,``Padding]
  let reading := [``AllPairs.adjusted,``AllPairs.gamma,``AllPairs.price,``AllPairs.matching,
    ``Paper.transform,``Paper.cost,``Paper.mu,``Paper.nu,``dg,``MeasureTheory.integral,
    ``AllPairs.parts,``AllPairs.ordered,``AllPairs.key,``Graph.sum,``Graph.matchings]
  let raw := [``AllPairs.System,``Signed,``seam,``ATG.Cycle.Fine.Level,``CochainComplex,
    ``CategoryTheory.Abelian,``ATG.Cycle.Fine.Length,``CochainComplex.mappingCone]
  let inputs := [``ActiveTheorem,``ForestTheorem,``EffectiveTheorem,``ActiveForests,
    ``DeletionRR,``ForestRR,``AllPairs.Sources,``Paper.Sources,``Paper.ActiveForests,
    ``Paper.DeletionRR,``Paper.ForestRR,``ActiveRR]
  let higher := [``WideRule,``UnitSections,``Inertia]
  let num := [``Quantitative.intrinsic,``χ,``RimEuler.polynomial,``RimEuler.value]
  let printSide := [``ForestTheorem,``EffectiveTheorem,``ForestRR,``DeletionRR]
  let uncut := [``ForestTheorem,``ForestRR]
  let cut := [``EffectiveTheorem,``DeletionRR]
  let viaCone := [``ActiveTheorem,``ActiveForests,``ActiveRR,``Paper.ActiveForests]
  let math := [``SimpleGraph.IsAcyclic,``SimpleGraph.Walk.IsCycle,``HasSum,``signedLength]
  -- Direct definitions and the edges of the dependency graph.
  inspectOne ``AllPairs.System true [``CategoryTheory.Abelian,``CochainComplex,``CochainComplex.mappingCone,
    ``ATG.Cycle.Fine.Length,``Below,``Mix.Single,``AllPairs.Le,``Hfun]
    (blocked ++ inputs ++ higher ++ num ++ [``Spectrum,``Graph.sum,``normalization,``atAll])
  inspectOne ``RimOnly false [``Spectrum.fourier,``AllPairs.parts,``Label] (blocked ++ inputs ++ higher ++ num)
  inspectOne ``WideRule false (raw ++ [``Allowance,``fee,``full]) (blocked ++ inputs ++ num)
  inspectOne ``UnitSections false (raw ++ [``rectangle]) (blocked ++ inputs ++ [``WideRule,``Inertia,``atAll])
  inspectOne ``AllPairs.normalization false (raw ++ [``Paper.unitLength,``rectangle])
    (blocked ++ inputs ++ higher ++ num ++ [``Graph.sum,``atAll])
  inspectOne ``ForestTheorem false (raw ++ reading ++ math ++ [``normalization])
    (blocked ++ cut ++ viaCone ++ num ++ higher ++ [``Graph.forest,``ForestRR])
  inspectOne ``EffectiveTheorem false (raw ++ reading ++ math ++ [``SimpleGraph.induce,``Paper.mass,``Paper.plus,``normalization])
    (blocked ++ uncut ++ viaCone ++ num ++ higher ++ [``Graph.forest,``DeletionRR])
  inspectOne ``ActiveTheorem false (raw ++ reading ++ math ++ [``AllPairs.same,``Pin.slot,``complex,``FiniteH])
    (blocked ++ printSide ++ num ++ higher ++ [``Graph.forest,``normalization,``atAll,``ActiveForests])
  inspectOne ``ForestRR false (raw ++ reading ++ [``Graph.forest,``atAll,``normalization])
    (blocked ++ cut ++ viaCone ++ num ++ higher)
  inspectOne ``DeletionRR false (raw ++ reading ++ [``Graph.forest,``Graph.subgraph,``Paper.mass,``Paper.plus])
    (blocked ++ uncut ++ viaCone ++ num ++ higher)
  inspectOne ``ActiveForests false (raw ++ reading ++ [``Graph.forest,``AllPairs.same,``Pin.slot,``complex,``FiniteH])
    (blocked ++ printSide ++ num ++ higher ++ [``atAll,``normalization])
  inspectOne ``AllPairs.Sources false [``ActiveForests,``ForestRR,``DeletionRR] (blocked ++ num ++ higher)
  inspectOne ``AllPairs.atAll false (raw ++ [``Complexes.euler,``Raw.diagram])
    (blocked ++ inputs ++ higher ++ num ++ [``AllPairs.matching])
  inspectOne ``AllPairs.core false (raw ++ [``Background.pull,``Rebase.send,``fee,``chordCharge])
    (blocked ++ inputs ++ higher ++ num ++ [``atAll,``normalization])
  -- The codomain EulerData must not be an input (also checks hidden structure fields).
  inspectOne ``third_gap true [``ActiveRR,``Inertia] (blocked ++ [``Paper.ForestRR,``Paper.DeletionRR]) true
  inspectOne ``Paper.from_print true [``Paper.ForestRR,``Paper.DeletionRR]
    (blocked ++ viaCone ++ higher ++ num) true
  inspectOne ``Paper.from_active true [``Paper.ActiveForests,``Inertia]
    (blocked ++ [``Paper.DeletionRR,``Paper.ForestRR]) true
  inspectOne ``actual_cone true [``ActiveForests,``UnitSections,``Graph.forest]
    (blocked ++ printSide ++ num ++ [``WideRule,``Inertia]) true
  inspectOne ``AllPairs.from_active true [``ActiveForests,``UnitSections]
    (blocked ++ printSide ++ num ++ [``WideRule,``Inertia]) true
  inspectOne ``AllPairs.from_print true [``DeletionRR,``ForestRR]
    (blocked ++ viaCone ++ higher ++ num) true
  inspectOne ``AllPairs.core_data true [``ActiveForests,``DeletionRR,``ForestRR,``WideRule]
    (blocked ++ num) true
  inspectOne ``original_width true (raw ++ reading ++ math ++ [``EffectiveTheorem])
    (blocked ++ num ++ viaCone ++ higher ++ uncut) true
  inspectOne ``equation_four true (reading ++ [``EffectiveTheorem])
    (blocked ++ num ++ viaCone ++ higher ++ uncut) true
  inspectOne ``original_forest true (reading ++ [``ForestTheorem])
    (blocked ++ num ++ viaCone ++ higher ++ cut) true
  inspectOne ``AllPairs.third true (raw ++ reading ++ math ++ [``ForestTheorem,``EffectiveTheorem])
    (blocked ++ num ++ viaCone ++ higher ++ [``AllPairs.core]) true
  inspectOne ``third_by_cone true (reading ++ math ++ [``ActiveTheorem,``UnitSections])
    (blocked ++ num ++ printSide ++ [``WideRule,``Inertia,``AllPairs.core]) true
  inspectOne ``arithmetic_data true [``ForestTheorem,``EffectiveTheorem,``Fields.level,``Models.Continuation]
    (blocked ++ num ++ viaCone ++ higher) true
  inspectOne ``arithmetic_cone true [``ActiveTheorem,``UnitSections,``Fields.level,``Models.Continuation]
    (blocked ++ num ++ printSide ++ [``WideRule,``Inertia]) true
  inspectOne ``uniform_small true (raw ++ [``WideRule,``AllPairs.Sources,``Book2283,``Count])
    (diag ++ trace ++ geometry ++ structureInputs ++ [``ZeroCount,``separatedFormula,``Control,``squeeze_bound]) true
  inspectOne ``AllPairs.printed true (raw ++ [``Book2283,``ForestTheorem,``EffectiveTheorem,
    ``separatedFormula,``ZeroCount,``WideRule,``Original])
    (diag ++ trace ++ structureInputs ++ viaCone ++ [``uniform_small,``squeeze_bound]) true
  inspectOne ``AllPairs.cones true (raw ++ [``Book2283,``ActiveTheorem,``separatedFormula,``ZeroCount,``Original])
    (diag ++ trace ++ structureInputs ++ printSide ++ [``uniform_small,``squeeze_bound]) true
  inspectOne ``AllPairs.corollary true (raw ++ [``Corollary65,``ForestTheorem,``EffectiveTheorem,
    ``separatedFormula,``ZeroCount,``WideRule,``Original])
    (diag ++ trace ++ structureInputs ++ viaCone ++ [``uniform_small,``squeeze_bound,``Book2283]) true
  -- Native cone computation and its two endpoint corrections.
  let conesCore := [``pin_difference,``cone_difference,``boundary,``telescope,``component,``five,
    ``Rep.descend,``loss_zero,``CochainComplex.mappingCone.triangleh,
    ``CategoryTheory.Functor.reflects_exact_of_faithful]
  inspectOne ``RimEuler.boundary false [``component,``telescope,``five,``Rep.descend] (blocked ++ inputs)
  inspectOne ``pin_difference false conesCore (blocked ++ inputs ++ higher)
  inspectOne ``full_sum false [``complete_sum,``amplitude_stage,``Pin.bounded,``signedLength] (blocked ++ inputs ++ higher)
  inspectOne ``Graph.criterion false [``Graph.leaf_acyclic,``Graph.leaf,``Graph.along_path,
    ``SimpleGraph.Walk.IsCycle.rotate,``SimpleGraph.IsAcyclic.path_unique] (blocked ++ inputs)
  inspectOne ``Graph.subcriterion false [``Graph.criterion,``Graph.deleting,``Graph.lift] (blocked ++ inputs)
  inspectOne ``Paper.transform_eq false [``Paper.original_integral,``book_packet,``inverse_matrix,``packet_balanced]
    (blocked ++ inputs)
  inspectOne ``third_gap false (conesCore ++ [``star_difference,``cut_polynomial,``slot_price,
    ``one_axis,``all_axes,``rewrite_width,``normal_forest,``band_eq])
    (closed ++ printSide ++ [``Paper.DeletionRR,``Paper.ForestRR])
  inspectOne ``Paper.from_print false [``Paper.by_deletion,``Paper.by_change,``Paper.by_missing,
    ``Paper.signed,``Paper.match_delta,``Graph.difference,``Paper.match_eq]
    (closed ++ viaCone ++ higher ++ [``pin_difference,``third_gap])
  inspectOne ``Paper.from_active false (conesCore ++ [``third_gap,``Paper.active_source,``Paper.match_eq])
    (closed ++ printSide ++ [``Paper.ForestRR,``Paper.DeletionRR,``Paper.from_print])
  let priceCone := [``compare_stars,``AllPairs.star_one,``keep_all,``Graph.centered,``cut_value,``match_delta,
      ``forest_from_active,``unit_value,``actual_cone,``Graph.difference] ++ conesCore
  inspectOne ``Paper.formula_four false [``signed_difference,``one_axis,``slot_price,``Paper.active_source]
    (closed ++ printSide ++ [``Paper.DeletionRR,``Paper.ForestRR])
  inspectOne ``forest_from_active true [``ActiveForests,``UnitSections] (blocked ++ printSide ++ [``WideRule]) true
  inspectOne ``forest_from_active false [``unit_value,``rectangle_value,``actual_matching,``ForestRR,``ActiveForests]
    (blocked ++ cut ++ [``ForestTheorem,``actual_cone,``WideRule,``Inertia])
  inspectOne ``actual_cone false priceCone
    (blocked ++ cut ++ [``ForestTheorem,``SlotFinite,``WideRule,``AllPairs.inertia,``Inertia,``AllPairs.from_print])
  inspectOne ``deletion_from_active false (priceCone ++ [``effective])
    (blocked ++ [``EffectiveTheorem,``lens_price,``price_print,``AllPairs.from_print])
  inspectOne ``price_print false (conesCore ++ [``DeletionRR,``Paper.restore])
    (blocked ++ viaCone ++ uncut ++ [``actual_cone])
  inspectOne ``price_active false (priceCone ++ [``RimEuler.unique])
    (blocked ++ cut ++ [``ForestTheorem,``price_print])
  let byChange := [``signed,``Paper.join_split,``Paper.split_mass,``match_plus,``AllPairs.independent,
      ``match_delta,``Graph.difference,``breaks,``deleted_forest,``canonical_defect,``value_identity]
  inspectOne ``as_width false (byChange ++ [``direct_width,``width_canonical,``canonical_value,``band_eq,
    ``Background.at_pull,``reference,``widths_eq,``AllPairs.read])
    (blocked ++ viaCone ++ higher ++ uncut ++ [``actual_cone,``pin_difference])
  inspectOne ``as_unary false byChange (blocked ++ viaCone ++ higher ++ uncut)
  inspectOne ``as_forest false [``direct_forest,``AllPairs.missing,``forest_of_miss,``written,
    ``Graph.pair_sum,``Paper.pair_price,``canonical_value,``ForestRR]
    (blocked ++ viaCone ++ higher ++ cut ++ [``AllPairs.signed])
  -- Actual graph and real-place conventions, rather than a hypothesis on the rim polynomial.
  let parsed := [``Graph.subcriterion,``has_delta,``has_value,``full_sum,``complete_sum]
  let two := byChange ++ [``as_width,``as_unary,``as_forest,``AllPairs.from_print]
  inspectOne ``AllPairs.from_print false two (closed ++ viaCone ++ higher ++ [``actual_cone,``pin_difference])
  inspectOne ``AllPairs.from_active false (two ++ priceCone ++ [``deletion_from_active])
    (closed ++ [``WideRule,``Inertia,``EffectiveTheorem,``ForestTheorem])
  inspectOne ``AllPairs.core_data false (two ++ priceCone ++ [``AllPairs.from_active,``unit_higher]) closed
  inspectOne ``AllPairs.via_reindex false [``Paper.from_active,``Paper.from_print,``Background.transported,
    ``Background.normalization,``Rebase.same_complex,``common,``restricted]
    (closed ++ [``AllPairs.core_data,``AllPairs.from_active,``AllPairs.from_print])
  inspectOne ``read_complex false [``Rebase.at_band,``Background.back,``AllPairs.back,``Rebase.expand]
    (blocked ++ inputs ++ higher)
  inspectOne ``Rebase.frame false [``Rebase.guard,``Rebase.same_cube]
    (diag ++ trace ++ analysis ++ inputs ++ structureInputs)
  inspectOne ``count_labels false [``exact_pairs,``AllPairs.covers,``key_injective] (blocked ++ inputs)
  inspectOne ``AllPairs.original_width false (parsed ++ byChange ++ [``extend_mass,``global_at])
    (blocked ++ uncut ++ viaCone ++ higher)
  inspectOne ``equation_four false (parsed ++ [``original_unary,``signed,``Paper.join_split,``Paper.split_mass,``deleted_forest])
    (blocked ++ uncut ++ viaCone ++ higher)
  inspectOne ``original_forest false [``Graph.leaf_acyclic,``AllPairs.missing,``forest_of_miss]
    (blocked ++ cut ++ viaCone ++ higher)
  inspectOne ``cross_band false (byChange ++ parsed) (blocked ++ uncut ++ viaCone ++ higher)
  inspectOne ``AllPairs.third false (two ++ parsed ++ [``AllPairs.forest_iff,``effective_iff])
    (closed ++ viaCone ++ higher ++ [``pin_difference])
  inspectOne ``third_by_cone false (two ++ priceCone ++ [``active_iff_full,``Graph.subcriterion,``full_sum,``deletion_from_active])
    (closed ++ [``EffectiveTheorem,``ForestTheorem,``WideRule,``Inertia])
  inspectOne ``arithmetic_data false [``AllPairs.third,``arch_total] (closed ++ higher ++ viaCone)
  inspectOne ``arithmetic_cone false (priceCone ++ [``third_by_cone,``arch_total]) closed
  inspectOne ``arithmetic_zero false [``field_null,``null_iff,``ZeroCount.energy_converges,``original_forest]
    (diag ++ trace ++ geometry ++ higher ++ cut ++ structureInputs)
  inspectOne ``by_energy false [``field_null,``ZeroCount.energy_converges,``key_injective,``read_price,``packet_graph]
    (diag ++ trace ++ geometry ++ structureInputs)
  inspectOne ``uniform_small false (two ++ priceCone ++ [``AllPairs.core_data,``joint_bound,``squeeze_bound,
      ``core_inertia,``bracket,``book_iff,``AllPairs.widths,``Interpolate.joint])
    (diag ++ trace ++ geometry ++ [``ZeroCount,``separatedFormula,``one_small_edge,``small_edge])
  let app := two ++ priceCone ++ [``AllPairs.core_data,``Rebase.frame,``Rebase.same_cube,``read_euler,
    ``read_width,``core_inertia,``order_free,``cycle_of_volume,``fromCuts,``Fine.formula,
    ``Volume.laws,``Link.compare,``Link.rise_mono,``Link.rise_zero_iff,``Raw.inject,``EulerInputs.deletion,
    ``Fixed.padding,``book_iff,``value_identity,``Original.frame]
  inspectOne ``all_cycle false app (diag ++ [``uniform_small,``AllPairs.via_reindex,``cycle_clean])
  inspectOne ``AllPairs.printed false (app ++ parsed ++ [``all_cycle,``AllPairs.forest_iff,``effective_iff])
    (diag ++ [``uniform_small,``AllPairs.via_reindex])
  inspectOne ``AllPairs.cones false (app ++ [``active_iff_full,``all_cycle,``full_sum]) diag
  inspectOne ``AllPairs.corollary false (app ++ [``AllPairs.printed,``direct,``at_occurrence,``Corollary65]) diag
  inspectOne ``with_energy false (app ++ [``AllPairs.corollary,``rim_energy,``field_null]) diag
  inspectOne ``all_triangle false (app ++ [``triangle_chord,``all_cycle]) diag
  -- The converse theorem and test constructions stay below the main result.
  inspectOne ``AllPairs.active_iff false (priceCone ++ [``active_of_print,``finite_cuts,``price_print])
    (trace ++ analysis ++ geometry ++ structureInputs)
  inspectOne ``Diagnostic.after_deleting_either false [``Diagnostic.cancellation,``Diagnostic.both_endpoints,
    ``Diagnostic.strict_change,``Diagnostic.diag_fees,``Example.turn] trace
  inspectOne ``RimEuler.Vector.run false [``RimEuler.Vector.fail_active,``RimEuler.Vector.fail_deletion,
    ``RimEuler.Vector.impossible_data,``RimEuler.Vector.flat_works,``RimEuler.Vector.balance] trace
  inspectOne ``RimEuler.Graded.arbitrary_value false [``RimEuler.Graded.total,``RimEuler.Graded.fails_wide,
    ``RimEuler.Graded.evaluate,``RimEuler.Graded.data,``AllPairs.active_of_print,``Diagnostic.free_constant]
    (trace ++ [``uniform_small,``separatedFormula])

set_option maxHeartbeats 0 in
run_cmd do
  spine ``RimEuler.AllPairs.System.mk [`sort,`Group,`Fintype,`Nat,`ATG.Cycle.Fine.Level,
      `sort,`CategoryTheory.Category,`CategoryTheory.Abelian,`ATG.Cycle.Fine.Length,`sort,
      `CategoryTheory.Category,`CategoryTheory.Abelian,`CategoryTheory.Functor,`CategoryTheory.Functor.Full,`CategoryTheory.Functor.Faithful,
      `CategoryTheory.Limits.PreservesFiniteLimits,`CategoryTheory.Limits.PreservesFiniteColimits,`arrow,`arrow,`arrow,
      `arrow,`arrow,`arrow,`arrow]
  spine ``RimEuler.AllPairs.ForestTheorem [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`RimEuler.AllPairs.System,`MeasurableSpace,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.AllPairs.EffectiveTheorem [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`RimEuler.AllPairs.System,`MeasurableSpace,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.AllPairs.ActiveTheorem [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`RimEuler.AllPairs.System,`MeasurableSpace,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.AllPairs.ForestRR [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`MeasurableSpace,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.AllPairs.DeletionRR [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`MeasurableSpace,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.AllPairs.ActiveForests [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`MeasurableSpace,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.AllPairs.Sources [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`MeasurableSpace,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.AllPairs.WideRule [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RimEuler.AllPairs.UnitSections [`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,`Nat,
      `RimEuler.AllPairs.System]
  spine ``RimEuler.AllPairs.RimOnly [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`Real,`ATG.Cycle.Fine.Analytic.Spectrum,`RimEuler.Div,`RimEuler.AllPairs.Outside]
  spine ``RimEuler.third_gap [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`ATG.Cycle.Fine.Complexes,`ATG.Cycle.Fine.Analytic.Spectrum,`RimEuler.ActiveRR,`Eq,
      `SlotBridge.Inertia]
  spine ``RimEuler.Paper.from_print [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`MeasurableSpace,`MeasurableSingletonClass,`ATG.Cycle.Fine.Complexes,`ATG.Cycle.Fine.Analytic.Spectrum,
      `RimEuler.Paper.ForestRR,`RimEuler.Paper.DeletionRR,`Eq]
  spine ``RimEuler.Paper.from_active [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`MeasurableSpace,`MeasurableSingletonClass,`ATG.Cycle.Fine.Complexes,`ATG.Cycle.Fine.Analytic.Spectrum,
      `RimEuler.Paper.ActiveForests,`Eq,`SlotBridge.Inertia]
  spine ``RimEuler.AllPairs.actual_cone [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`Real,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,
      `ATG.Cycle.Fine.Analytic.Spectrum,`Eq,`RimEuler.AllPairs.UnitSections,`RimEuler.AllPairs.ActiveForests,`RimEuler.Div,
      `RimEuler.AllPairs.Outside,`RimEuler.Pin,`RimEuler.Graph.forest]
  spine ``RimEuler.AllPairs.deletion_from_active [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Analytic.Spectrum,
      `Eq,`RimEuler.AllPairs.UnitSections,`RimEuler.AllPairs.ActiveForests]
  spine ``RimEuler.AllPairs.from_print [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Analytic.Spectrum,
      `RimEuler.AllPairs.Outside,`arrow,`Eq,`RimEuler.AllPairs.Silent,`RimEuler.Background.Null,
      `RimEuler.AllPairs.ForestRR,`RimEuler.AllPairs.DeletionRR]
  spine ``RimEuler.AllPairs.from_active [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Analytic.Spectrum,
      `RimEuler.AllPairs.Outside,`Eq,`arrow,`RimEuler.AllPairs.Silent,`RimEuler.Background.Null,
      `RimEuler.AllPairs.UnitSections,`RimEuler.AllPairs.ActiveForests]
  spine ``RimEuler.AllPairs.as_width [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`Real,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,
      `ATG.Cycle.Fine.Analytic.Spectrum,`RimEuler.AllPairs.Outside,`arrow,`Eq,`RimEuler.AllPairs.Silent,
      `RimEuler.Background.Null,`RimEuler.AllPairs.DeletionRR,`RimEuler.Div,`Eq]
  spine ``RimEuler.AllPairs.as_unary [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Analytic.Spectrum,
      `RimEuler.AllPairs.Outside,`arrow,`Eq,`RimEuler.AllPairs.Silent,`RimEuler.Background.Null,
      `RimEuler.AllPairs.DeletionRR,`arrow,`arrow,`ATG.Cycle.Edge,`Real]
  spine ``RimEuler.AllPairs.as_forest [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Analytic.Spectrum,
      `RimEuler.AllPairs.Outside,`arrow,`Eq,`RimEuler.AllPairs.Silent,`RimEuler.Background.Null,
      `RimEuler.AllPairs.ForestRR,`arrow,`arrow,`ATG.Cycle.Edge,`Eq]
  spine ``RimEuler.AllPairs.direct_width [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`Real,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,
      `ATG.Cycle.Fine.Analytic.Spectrum,`RimEuler.AllPairs.Outside,`Eq,`RimEuler.AllPairs.DeletionRR,`RimEuler.Div,
      `RimEuler.AllPairs.RimOnly]
  spine ``RimEuler.AllPairs.widths [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`Real,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,
      `ATG.Cycle.Fine.Analytic.Spectrum,`RimEuler.AllPairs.Outside,`Eq,`RimEuler.AllPairs.WideRule,`RimEuler.AllPairs.Sources,
      `RimEuler.Div,`RimEuler.AllPairs.RimOnly]
  spine ``RimEuler.AllPairs.unary [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`Real,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,
      `ATG.Cycle.Fine.Analytic.Spectrum,`RimEuler.AllPairs.Outside,`Eq,`RimEuler.AllPairs.WideRule,`RimEuler.AllPairs.Sources,
      `RimEuler.Div,`RimEuler.AllPairs.RimOnly,`ATG.Cycle.Edge,`arrow]
  spine ``RimEuler.AllPairs.forest_case [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`Real,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,
      `ATG.Cycle.Fine.Analytic.Spectrum,`RimEuler.AllPairs.Outside,`Eq,`RimEuler.AllPairs.WideRule,`RimEuler.AllPairs.Sources,
      `RimEuler.Div,`RimEuler.AllPairs.RimOnly,`ATG.Cycle.Edge,`Eq]
  spine ``RimEuler.AllPairs.core_data [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Analytic.Spectrum,
      `RimEuler.AllPairs.Outside,`Eq,`RimEuler.AllPairs.WideRule,`RimEuler.AllPairs.Sources,`arrow,
      `RimEuler.AllPairs.Silent,`RimEuler.Background.Null]
  spine ``RimEuler.AllPairs.original_width [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`Real,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,
      `ATG.Cycle.Fine.Analytic.Spectrum,`Eq,`RimEuler.AllPairs.EffectiveTheorem,`RimEuler.Div,`RimEuler.AllPairs.Outside,
      `RimEuler.AllPairs.RimOnly]
  spine ``RimEuler.AllPairs.original_forest [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`Real,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,
      `ATG.Cycle.Fine.Analytic.Spectrum,`RimEuler.AllPairs.ForestTheorem,`RimEuler.Div,`RimEuler.AllPairs.Outside,`RimEuler.AllPairs.RimOnly,
      `ATG.Cycle.Edge,`Eq]
  spine ``RimEuler.AllPairs.equation_four [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`Real,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,
      `ATG.Cycle.Fine.Analytic.Spectrum,`RimEuler.AllPairs.EffectiveTheorem,`RimEuler.Div,`RimEuler.AllPairs.Outside,`RimEuler.AllPairs.RimOnly,
      `ATG.Cycle.Edge,`arrow]
  spine ``RimEuler.AllPairs.third [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`Real,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,
      `ATG.Cycle.Fine.Analytic.Spectrum,`Eq,`RimEuler.AllPairs.ForestTheorem,`RimEuler.AllPairs.EffectiveTheorem,`RimEuler.Div,
      `RimEuler.AllPairs.Outside,`RimEuler.AllPairs.RimOnly]
  spine ``RimEuler.AllPairs.third_by_cone [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`Real,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,
      `ATG.Cycle.Fine.Analytic.Spectrum,`Eq,`RimEuler.Div,`RimEuler.AllPairs.Outside,`RimEuler.AllPairs.RimOnly,
      `RimEuler.AllPairs.UnitSections,`RimEuler.AllPairs.ActiveTheorem]
  spine ``RimEuler.AllPairs.cross_band [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`Real,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,
      `ATG.Cycle.Fine.Analytic.Spectrum,`Eq,`RimEuler.AllPairs.EffectiveTheorem,`RimEuler.Div,`RimEuler.AllPairs.Outside,
      `RimEuler.AllPairs.RimOnly,`Real,`RimEuler.Div,`Eq,`Eq]
  spine ``RimEuler.AllPairs.arithmetic_data [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `Real,`RimEuler.Div,`RimEuler.AllPairs.Outside,`RimEuler.AllPairs.System,`RimEuler.AllPairs.RimOnly,
      `RimEuler.AllPairs.ForestTheorem,`RimEuler.AllPairs.EffectiveTheorem]
  spine ``RimEuler.AllPairs.arithmetic_cone [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `Real,`RimEuler.Div,`RimEuler.AllPairs.Outside,`RimEuler.AllPairs.System,`RimEuler.AllPairs.RimOnly,
      `RimEuler.AllPairs.UnitSections,`RimEuler.AllPairs.ActiveTheorem]
  spine ``RimEuler.AllPairs.arithmetic_zero [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `Real,`RimEuler.Div,`RimEuler.AllPairs.Outside,`RimEuler.AllPairs.System,`RimEuler.AllPairs.RimOnly,
      `ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.AllPairs.ForestTheorem,`ATG.Cycle.Edge,`Eq]
  spine ``RimEuler.AllPairs.uniform_small [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`MeasurableSpace,`MeasurableSingletonClass,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Analytic.Spectrum,
      `Real,`Real,`Quantitative.Book2283,`ATG.Cycle.Fine.Analytic.Count,`LT.lt,
      `LT.lt,`LE.le,`Eq,`RimEuler.AllPairs.WideRule,`RimEuler.AllPairs.Sources]
  spine ``RimEuler.AllPairs.all_cycle [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `Real,`RimEuler.AllPairs.System,`Quantitative.Book2283,`ATG.Cycle.Fine.Fields.separatedFormula,`ATG.Cycle.Fine.Fields.ZeroCount,
      `RimEuler.AllPairs.Sources,`RimEuler.AllPairs.WideRule,`RimEuler.AllPairs.Outside,`SlotBridge.Original,`RimEuler.Div,
      `RimEuler.AllPairs.RimOnly]
  spine ``RimEuler.AllPairs.all_artin [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `Real,`RimEuler.AllPairs.System,`Quantitative.Corollary65,`ATG.Cycle.Fine.Fields.separatedFormula,`ATG.Cycle.Fine.Fields.ZeroCount,
      `RimEuler.AllPairs.Sources,`RimEuler.AllPairs.WideRule,`RimEuler.AllPairs.Outside,`SlotBridge.Original,`RimEuler.Div,
      `RimEuler.AllPairs.RimOnly]
  spine ``RimEuler.AllPairs.all_triangle [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Real,
      `RimEuler.AllPairs.System,`Quantitative.Book2283,`ATG.Cycle.Fine.Fields.separatedFormula,`ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.AllPairs.Sources,
      `RimEuler.AllPairs.WideRule,`RimEuler.AllPairs.Outside,`SlotBridge.Original,`RimEuler.Div]
  spine ``RimEuler.AllPairs.printed [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `Real,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Fields.separatedFormula,`ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.AllPairs.WideRule,
      `RimEuler.AllPairs.Outside,`SlotBridge.Original,`RimEuler.Div,`RimEuler.AllPairs.RimOnly,`Quantitative.Book2283,
      `RimEuler.AllPairs.ForestTheorem,`RimEuler.AllPairs.EffectiveTheorem]
  spine ``RimEuler.AllPairs.cones [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `Real,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Fields.separatedFormula,`ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.AllPairs.WideRule,
      `RimEuler.AllPairs.Outside,`SlotBridge.Original,`RimEuler.Div,`RimEuler.AllPairs.RimOnly,`Quantitative.Book2283,
      `RimEuler.AllPairs.ActiveTheorem]
  spine ``RimEuler.AllPairs.corollary [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `Real,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Fields.separatedFormula,`ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.AllPairs.WideRule,
      `RimEuler.AllPairs.Outside,`SlotBridge.Original,`RimEuler.Div,`RimEuler.AllPairs.RimOnly,`Quantitative.Corollary65,
      `RimEuler.AllPairs.ForestTheorem,`RimEuler.AllPairs.EffectiveTheorem]
  spine ``RimEuler.AllPairs.with_energy [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Nat,
      `Real,`RimEuler.AllPairs.System,`ATG.Cycle.Fine.Fields.separatedFormula,`ATG.Cycle.Fine.Fields.ZeroCount,`RimEuler.AllPairs.WideRule,
      `RimEuler.AllPairs.Outside,`SlotBridge.Original,`RimEuler.Div,`Quantitative.Corollary65,`RimEuler.AllPairs.ForestTheorem,
      `RimEuler.AllPairs.EffectiveTheorem,`RimEuler.AllPairs.zeroOutside]
  spine ``RimEuler.Graded.arbitrary_value [`sort,`sort,`Group,`Fintype,`ATG.Cycle.Fine.Level,
      `Nat,`Real,`MeasurableSpace,`MeasurableSingletonClass,`ATG.Cycle.Fine.Analytic.Spectrum,
      `Eq,`RimEuler.Div,`RimEuler.AllPairs.Outside,`RimEuler.AllPairs.RimOnly,`arrow,
      `Real]
end AxisAudit
#check @RimEuler.Rep.descend
#check @RimEuler.five
#check @RimEuler.component
#check @RimEuler.telescope
#check @RimEuler.boundary
#check @RimEuler.cone_difference
#check @RimEuler.Pin.actual
#check @RimEuler.Pin.bounded
#print axioms RimEuler.pin_difference
#check @RimEuler.pin_difference
#check @RimEuler.full_sum
#check @RimEuler.alternating_eq
#check @RimEuler.edge_inj
#check @RimEuler.forest_iff
#check @RimEuler.deleted_forest
#check @RimEuler.choice_iff
#check @RimEuler.poly_change
#check @RimEuler.written
#check @RimEuler.Paper.transform_eq
#check @RimEuler.Paper.adjusted_eq
#check @RimEuler.slot_price
#print axioms RimEuler.third_gap
#check @RimEuler.third_gap
#check @RimEuler.Paper.from_active
#check @RimEuler.Paper.from_print
#check @RimEuler.Paper.price_from_active
#check @RimEuler.Paper.price_from_print
#check @RimEuler.field_active
#check @RimEuler.field_print
#check @RimEuler.cycle_print
#check @RimEuler.cycle_actual
#check @RimEuler.triangle_actual
#check @RimEuler.triangle_print
#check @RimEuler.Rebase.same_complex
#check @RimEuler.Rebase.frame
#check @RimEuler.Background.transported
#check @RimEuler.cycle_clean
#check @RimEuler.cycle_artin
#check @RimEuler.Graph.criterion
#check @RimEuler.Graph.deleting
#check @RimEuler.Graph.subcriterion
#check @RimEuler.field_null
#check @RimEuler.Vector.endpoints
#check @RimEuler.Vector.not_monic
#check @RimEuler.Vector.run
#print axioms RimEuler.Graded.arbitrary_value
#check @RimEuler.Graded.arbitrary_value
#check @RimEuler.Graded.example_all
#check @RimEuler.Graded.fails_wide
#check @RimEuler.AllPairs.count_extra
#check @RimEuler.AllPairs.exact_pairs
#check @RimEuler.AllPairs.square_pair
#check @RimEuler.AllPairs.global_at
#check @RimEuler.AllPairs.agrees_across
#check @RimEuler.AllPairs.read_complex
#check @RimEuler.AllPairs.read_euler
#check @RimEuler.AllPairs.read_width
#check @RimEuler.AllPairs.common
#check @RimEuler.AllPairs.via_reindex
#check @RimEuler.AllPairs.actual_cone
#check @RimEuler.AllPairs.effective
#check @RimEuler.AllPairs.deletion_from_active
#check @RimEuler.AllPairs.price_active
#check @RimEuler.AllPairs.price_print
#check @RimEuler.AllPairs.lens_price
#check @RimEuler.AllPairs.signed
#check @RimEuler.AllPairs.independent
#check @RimEuler.AllPairs.direct_width
#check @RimEuler.AllPairs.as_width
#check @RimEuler.AllPairs.as_unary
#check @RimEuler.AllPairs.as_forest
#check @RimEuler.AllPairs.from_print
#check @RimEuler.AllPairs.from_active
#check @RimEuler.AllPairs.core_data
#check @RimEuler.AllPairs.widths
#check @RimEuler.AllPairs.equal_poles
#check @RimEuler.AllPairs.unary
#check @RimEuler.AllPairs.forest_case
#check @RimEuler.AllPairs.active_iff
#check @RimEuler.AllPairs.forest_iff
#check @RimEuler.AllPairs.effective_iff
#check @RimEuler.AllPairs.active_iff_full
#print axioms RimEuler.AllPairs.original_width
#check @RimEuler.AllPairs.original_width
#check @RimEuler.AllPairs.original_unary
#print axioms RimEuler.AllPairs.equation_four
#check @RimEuler.AllPairs.equation_four
#print axioms RimEuler.AllPairs.original_forest
#check @RimEuler.AllPairs.original_forest
#print axioms RimEuler.AllPairs.third
#check @RimEuler.AllPairs.third
#print axioms RimEuler.AllPairs.third_by_cone
#check @RimEuler.AllPairs.third_by_cone
#check @RimEuler.AllPairs.cross_band
#check @RimEuler.AllPairs.by_energy
#check @RimEuler.AllPairs.rim_energy
#check @RimEuler.AllPairs.arithmetic_zero
#print axioms RimEuler.AllPairs.arithmetic_data
#check @RimEuler.AllPairs.arithmetic_data
#print axioms RimEuler.AllPairs.arithmetic_cone
#check @RimEuler.AllPairs.arithmetic_cone
#print axioms RimEuler.AllPairs.uniform_small
#check @RimEuler.AllPairs.uniform_small
#print axioms RimEuler.AllPairs.all_cycle
#check @RimEuler.AllPairs.all_cycle
#check @RimEuler.AllPairs.all_triangle
#check @RimEuler.AllPairs.all_artin
#print axioms RimEuler.AllPairs.printed
#check @RimEuler.AllPairs.printed
#print axioms RimEuler.AllPairs.cones
#check @RimEuler.AllPairs.cones
#print axioms RimEuler.AllPairs.corollary
#check @RimEuler.AllPairs.corollary
#check @RimEuler.AllPairs.with_energy
#check @RimEuler.AllPairs.Diagnostic.free_constant
#check @RimEuler.AllPairs.Diagnostic.cancellation
#check @RimEuler.AllPairs.Diagnostic.both_endpoints
#check @RimEuler.AllPairs.Diagnostic.after_deleting_either
#check @RimEuler.AllPairs.Diagnostic.vary_constant

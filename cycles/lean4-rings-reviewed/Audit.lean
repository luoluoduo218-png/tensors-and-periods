import Pad
import Lean.Util.CollectAxioms
open Quantitative

/-! Audits the kernel environment after import. The type-only pass starts
from every constant in the theorem signature and unfolds structures
(including their constructors). The proof pass includes proof terms.
The two are deliberately separate. -/
set_option autoImplicit false
open Lean Lean.Elab.Command
open SlotBridge ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields

namespace PaddingAudit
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

set_option maxHeartbeats 0 in
run_cmd do
  let examples := [``Obstruction.node,``Obstruction.counterexample,``Example.build,``Example.succeeds]
  let cycles := [``cycle_of_frame,``triangle_of_frame,``cycle_of_separated,``cycle_of_volume,
    ``fromCuts,``Fine.formula,``Fine.fine,``artin_cycle,``cycle_fixed,
    ``cycle_volumeI,``triangle_volumeI,``cycle_book,``triangle_book,``cycle_corollary,``triangle_corollary]
  let geometry := [``CohomologyLaws,``Deletion,``EulerInputs,``EulerData,``Raw,``Original,``Inertia,
    ``SlotBridge.Volume,``SlotBridge.Frame,``Link.compare,``first_gap,``Volume.laws,
    ``Volume.exact_defect,``Family.Rules]
  let oldProof := [``Models.Analysis,``WeilLimit,``separatedFormula,``ZeroCount]
  let late := examples ++ cycles ++ geometry ++ oldProof
  let pad := [``Padding,``Fixed.padding,``Fixed.field,``second_gap,
    ``Padding.allowance,``Padding.rim,``Padding.switch,``Padding.supported]
  let control := [``Control,``Count,``Jet,``Control.cheaper,``Padding.representative]
  let switches := [``Switch,``Allowance,``Interpolate.four,``rrallow,``Quantitative.available]
  let lift := [``Facing,``cheap,``Interpolate.lift,``Output.at_center,``Output.masses,``endpoint_limits]
  let downstream := late ++ pad ++ control ++ switches ++ lift
  let bridge := [``Signed,``Rapid,``seam,``balance,``seamOf,``Spectrum.fourier,
    ``packet_balanced,``jet_iff,``Effective,``liftCost,``factor,``worst,``Fixed]
  let exact := [``WrittenAt,``WrittenOutput,``paperSize,``rows,``Room,``dg,``iteratedDeriv,
    ``MeasureTheory.integral,``Real.exp,``Complex.exp]
  let noSeams := downstream ++ bridge
  let convert := [``written_iff,``support_iff,``decay_shift_iff,``book_packet,``inverse_matrix,``packet_prod,
    ``transform_prod,``mode_integrable,``dt_dg]
  let paper := [``VolumeI,``Artin65,``Corollary65,``Book2283]
  let uniform := [``Output,``Interpolate,``Decay,``Room,``paperSize,``Quantitative.shift,``Quantitative.packet,``mode]
  let core := [``packet_balanced,``balanced_mode,``packet_seam,``signed_decay,``input_decay,``jet_iff,``weaken,
    ``seamOf,``Decay.rapid,``room_iff,``room,``Output.facing,``Output.support,``Output.bound,
    ``Interpolate.lift,``Output.on_ray,``Output.at_center,``domain_bound,``majorant,``translated,
    ``moment_bound,``mean_bound,``ray_integral,``left_tail,``right_tail,``ray_le,``liftCost,``cost_nn,
    ``MeasureTheory.integral_mono,``MeasureTheory.integral_add_left_eq_self]
  -- Read each external definition including its body or constructor fields.
  inspectOne ``Book2283 false (exact ++ [``BookMatch,``bookFourier])
    (noSeams ++ [``VolumeI,``Artin65,``Corollary65,``Interpolate,``Output,``SamePacket])
  inspectOne ``Corollary65 false (exact ++ [``IntegralJets,``integralF,``Models.Continuation.regular])
    (noSeams ++ [``VolumeI,``Book2283,``Artin65,``Interpolate,``Output,``SamePacket])
  inspectOne ``VolumeI false uniform (noSeams ++ [``Artin65,``Book2283,``Corollary65])
  inspectOne ``Artin65 false [``Output,``Interpolate,``MatchJets,``Models.Continuation.mult,
    ``artinMatrix,``mode,``Room,``paperSize] (noSeams ++ [``VolumeI,``SamePacket,``Book2283,``Corollary65])
  inspectOne ``Output true [``Decay,``paperSize,``Quantitative.shift,``tsupport] (noSeams ++ paper)
  inspectOne ``Fixed false uniform (downstream ++ paper ++ [``seam,``Spectrum.fourier,``liftCost])
  -- Verify the scope of the conversion from the cited results.
  inspectOne ``book_iff false convert (noSeams ++ [``Corollary65,``Artin65])
  inspectOne ``corollary_iff false [``integral_jets_iff,``integralF_jet,``integralF_strip,
    ``written_at_iff,``inverse_matrix,``transform_prod] (noSeams ++ [``VolumeI,``Book2283])
  inspectOne ``direct false [``at_occurrence,``same_integrand,``Quantitative.phase,``iteratedDeriv_zero,
    ``Models.Continuation.vanishes,``WrittenAt.map]
    (noSeams ++ [``corollary_iff,``integralF_jet,``Artin65,``VolumeI,``Models.Continuation.onLine])
  inspectOne ``volume_of_artin false [``MatchJets,``values_of_jets,``occurrences,``on_line,
    ``iteratedDeriv_zero,``Models.Continuation.zero_iff] (noSeams ++ [``direct,``Book2283])
  -- No spectral, geometric, or lift premise in the real-integral calculation.
  let noSpectral := late ++ pad ++ switches ++ control ++ paper ++
    [``Interpolate,``Spectrum,``SamePacket,``Interpolate.lift,``Fixed,``cheap]
  inspectOne ``Output.masses true [``Output,``Decay] (noSpectral ++ [``scale,``factor,``whole_bound]) true
  inspectOne ``Output.masses false [``Output.bound,``Output.all_moments,``whole_bound,
    ``tail_integral,``factor_even,``majorant,``moment_bound,``mean_bound,``translated] noSpectral
  inspectOne ``endpoint_limits false [``Output.masses,``right_rate,``left_rate,``squeezed]
    (noSpectral ++ [``Interpolate.trajectory])
  inspectOne ``Interpolate.trajectory false [``endpoint_limits,``Output.fourier,``Output.support]
    (late ++ pad ++ switches ++ control ++ paper)
  inspectOne ``Interpolate.lift true [``Interpolate,``SamePacket,``Decay]
    (downstream ++ [``liftCost,``jet_iff,``packet_balanced] ++ paper) true
  inspectOne ``Interpolate.lift false [``room_iff,``packet_seam,``Output.at_center,``Output.bound,
    ``ray_le,``ray_integral,``majorant,``translated,``Output.support] (late ++ pad ++ control ++ switches ++ paper)
  inspectOne ``rrallow true [``VolumeI] (downstream ++ bridge ++ [``Artin65]) true
  inspectOne ``rrallow false [``Interpolate.four,``Interpolate.switch,``switch_null,``packet_neg,
    ``paperSize_neg,``ray_disjoint,``Interpolate.lift,``Output.at_center]
    (late ++ pad ++ control ++ [``first_from_volume,``Quantitative.available])
  inspectOne ``Fixed.field true [``Fixed,``Jet,``Control] (late ++ pad ++ switches ++ lift ++ paper) true
  inspectOne ``Fixed.field false core (late ++ pad.erase ``Fixed.field ++ switches ++ paper ++
    [``Control.cheaper,``Padding.representative,``Control.estimate])
  inspectOne ``second_gap true [``VolumeI] (downstream ++ bridge ++ [``Artin65,``Corollary65]) true
  inspectOne ``second_gap false (core ++ [``VolumeI.fixed,``Fixed.field,``Fixed.padding])
    (late ++ switches ++ [``Control.cheaper,``Padding.allowance,``Control.estimate])
  -- Inertia mentions the definition of an allowance. Check the entire
  -- binder sequence as well, so that adding a separate availability
  -- assumption fails even though the symbol is already present.
  let common := [`sort,`sort,``Group,``Fintype,``Spectrum]
  let field := [``Field,``NumberField,``IsGalois,``NumberField.IsTotallyComplex]
  let model := [``Models,``Models.Continuation]
  spine ``second_gap (common ++ [``VolumeI])
  spine ``Fixed.field (common ++ [``Nat,`arrow,``Fixed,``Control,``LE.le,``Bool,``Signed,``Real,``Jet])
  spine ``rrallow (common ++ [``Real,``VolumeI,``LT.lt,``LT.lt])
  spine ``Output.masses [`sort,``Group,``Fintype,``Real,``Real,``Real,``Set,``Nat,`arrow,
    ``Quantitative.Test,``Quantitative.Test,``Output,``Decay,``LT.lt]
  spine ``corollary_padding ([`sort,`sort] ++ field ++ [``Fintype] ++ model ++ [``Corollary65])
  spine ``first_from_volume [`sort,`sort,``Group,``Fintype,``Nat,``Spectrum,``ATG.Cycle.Fine.Level,
    ``VolumeI,``Raw,``Inertia,``Original,``Eq,``Signed,``Real,``Seam.cut,``window,``Family,``Chain,`arrow]
  let c0 := [`sort] ++ field ++ [`sort,``Fintype]
  let c1 := [``separatedFormula,``ZeroCount,``Raw,``Real,``LE.le,``EulerData,``Inertia,
    ``Original,``Real,``Twist]
  spine ``cycle_fixed (c0 ++ [``Nat] ++ model ++ [``Nat,`arrow,``Fixed] ++ c1 ++ [``Eq])
  for (interp,cycle,tri) in [(``Book2283,``cycle_book,``triangle_book),
      (``Corollary65,``cycle_corollary,``triangle_corollary),
      (``VolumeI,``cycle_volumeI,``triangle_volumeI),(``Artin65,``cycle_artin65,``triangle_artin65)] do
    spine cycle (c0 ++ [``Nat] ++ model ++ [interp] ++ c1 ++ [``Eq])
    spine tri (c0 ++ model ++ [interp] ++ c1)
  let raw := [``Raw,``Original,``Inertia]
  let reserved := [``CohomologyLaws,``Deletion,``EulerInputs,``SlotBridge.Volume,``SlotBridge.Frame,
    ``Link.compare,``Volume.laws,``Family.Rules,``Diagram,``SlotLaws]
  let otherArithmetic := [``Models.Analysis,``WeilLimit,``separatedFormula]
  let steps := [``Fixed.padding,``Fixed.field,``Fixed.onLevel,``Count.control,``order_free,``cycle_of_frame,
    ``Volume.laws,``EulerInputs.deletion,``Padding.allowance,``Padding.rim,``Padding.supported,
    ``Link.compare,``Link.rise_mono,``Link.rise_zero_iff,``Raw.inject,``Original.frame,``fromCuts,``Fine.fine]
  let external := [``Raw,``Original,``Inertia,``EulerData,``ZeroCount,``Models.Continuation,``separatedFormula]
  let externalNoGoal := examples ++ reserved ++ pad ++ control ++ cycles ++
    [``first_from_volume,``first_gap,``SlotBridge.allow_of_padding,``Fixed,``rrallow,
     ``Interpolate.four,``Models.Analysis,``WeilLimit,``Volume.exact_defect,``Volume.two_terms]
  let proofExcludes := examples ++ [``joint_bound,``small_edge,``one_small_edge,``SlotBridge.allow_of_padding,``Volume.two_terms,
    ``Volume.exact_defect,``Diagram.defect,``Models.Analysis,``WeilLimit]
  inspectOne ``corollary_padding true [``Corollary65] (downstream ++ bridge ++ [``Book2283,``Artin65]) true
  inspectOne ``corollary_padding false (core ++ convert ++ [``direct,``at_occurrence,``Fixed.padding,
    ``first_index,``control_order,``Count.control])
    (examples ++ cycles ++ geometry ++ otherArithmetic ++ switches ++ [``corollary_iff,``integralF_jet])
  inspectOne ``on_all_levels false [``first_index,``control_order,``Fixed.padding,``Fixed.field,``weaken]
    (cycles ++ geometry ++ switches ++ otherArithmetic ++ examples)
  inspectOne ``Fixed.wide false [``Fixed.padding,``wide_of_reserve,``Fixed.charges,``incident_bound,
    ``Padding.allowance,``Padding.representative,``Control.cheaper,``cheap.edge,``incident]
    (examples ++ cycles ++ otherArithmetic ++ [``EulerInputs,``Original,``Inertia,``first_gap,``Volume.laws])
  inspectOne ``Interpolate.width false [``incident_bound,``Interpolate.four,``Interpolate.lift,``cheap.edge]
    (examples ++ cycles ++ otherArithmetic ++ pad ++ control ++ [``EulerInputs,``Inertia])
  inspectOne ``EulerData true [``intrinsic,``quadratic,``χ]
    (examples ++ cycles ++ control ++ pad ++ paper ++ [``traceSum,``Inertia,``Original,``Deletion])
  inspectOne ``order_free false [``EulerInputs,``EulerData,``matchingValue,``intrinsic]
    (examples ++ cycles ++ pad ++ paper ++ [``traceSum,``Inertia,``Original,``Deletion])
  inspectOne ``first_from_volume true (raw ++ [``VolumeI,``Chain])
    (externalNoGoal ++ [``EulerData,``ZeroCount,``separatedFormula,``Quantitative.available]) true
  inspectOne ``first_from_volume false (raw ++ [``first_gap,``Quantitative.available,``rrallow,``Interpolate.four,
    ``signed_decay,``widen_without_euler,``Propagation.result,``Link.compare,``Original.frame])
    (examples ++ pad ++ control ++ cycles ++ oldProof ++ [``EulerInputs,``EulerData,``SlotBridge.allow_of_padding])
  for t in [``cycle_book,``triangle_book] do
    inspectOne t true (external ++ [``Book2283]) (externalNoGoal ++ [``Artin65,``Corollary65,``VolumeI])
    inspectOne t false (core ++ external ++ steps ++ convert ++ [``Book2283,``book_iff,``cycle_fixed])
      (proofExcludes ++ [``Artin65,``Corollary65,``corollary_iff])
  for t in [``cycle_corollary,``triangle_corollary] do
    inspectOne t true (external ++ [``Corollary65]) (externalNoGoal ++ [``Artin65,``Book2283,``VolumeI])
    inspectOne t false (core ++ external ++ steps ++ convert ++ [``direct,``at_occurrence,``book_iff])
      (proofExcludes ++ [``Artin65,``corollary_iff,``integralF_jet,``volume_of_artin])
  -- Negative and positive controls must exercise real math without an external premise.
  inspectOne ``Obstruction.counterexample false [``Obstruction.pulse_pos,``Obstruction.centre,
    ``Obstruction.impossible,``Count.control,``extend_any] (cycles ++ geometry ++ oldProof ++
      [``Example.succeeds,``Artin65,``Book2283,``Corollary65])
  inspectOne ``Example.example_book true [] (paper ++ [``Fixed,``Padding]) true
  inspectOne ``Example.example_book false [``Example.example_estimate,``Example.built,
    ``Example.build_fit,``Example.coeff_nonzero,``Example.spin_quarter,``Example.coeff_bound,``book_iff]
    (cycles ++ geometry ++ oldProof ++ pad ++ [``Obstruction.impossible,``direct,``Corollary65,``Artin65])
  inspectOne ``Example.succeeds false [``Example.example_fixed,``Example.nonempty_packet,
    ``Example.example_padding,``Fixed.padding,``Example.example_estimate,``Padding.lift]
    (cycles ++ geometry ++ oldProof ++ paper ++ [``Obstruction.impossible])
  -- Quantitative use in ``3, proved without any cycle conclusion.
  spine ``two_end_trade (common ++ [``VolumeI])
  spine ``joint_bound (common ++ [``Real,``VolumeI,``Control,``LT.lt,``LT.lt])
  spine ``small_edge (common ++ [``Nat,``Real,``Real,``Real,``ATG.Cycle.Fine.Level,``Complexes,
    ``VolumeI,``Count,``LT.lt,``LT.lt,``EulerData,``Inertia,``Eq,``LE.le])
  spine ``one_small_edge ([`sort,`sort] ++ field ++ [``Fintype] ++ model ++
    [``Nat,``Real,``Real,``Real,``Complexes,``Book2283,``ZeroCount,``LT.lt,``LT.lt,``EulerData,``Inertia,``LE.le])
  let extra := [``joint_bound,``squeeze_bound,``small_edge,``one_small_edge,``bracket]
  inspectOne ``Interpolate.moving false [``Interpolate.moving_switch,``Output.masses,``ray_disjoint,
    ``right_rate,``left_rate,``TwoEnds.add] (late ++ pad ++ control ++ extra)
  inspectOne ``two_end_trade false [``Interpolate.moving,``input_decay,``rates,``packet_balanced]
    (late ++ pad ++ control ++ extra)
  inspectOne ``Interpolate.full_lift false [``output_jet,``Output.estimate,``Output.at_center,
    ``Output.support,``packet_seam] (late ++ pad ++ switches ++ extra ++ [``Control])
  inspectOne ``joint_bound true [``VolumeI,``Control] (late ++ pad ++ switches ++ lift ++
    extra ++ [``Controlled,``Interpolate.quotient]) true
  let joint := [``Interpolate.joint,``Interpolate.quotient,``Interpolate.full_lift,``output_jet,
    ``Control.cost,``Control.square,``spectrum_bound,``Interpolate.four,``combinedRank,``combinedCost]
  inspectOne ``joint_bound false joint (late ++ pad ++ [``squeeze_bound,``small_edge,``one_small_edge])
  let independent := examples ++ cycles ++ pad ++ reserved ++ [``SlotBridge.Raw,``Original,``first_gap,
    ``Volume.exact_defect,``Volume.two_terms,``separatedFormula,``traceSum,``WeilLimit]
  let estimate := [``bracket,``regular_width,``pick_parts,``split_cheap,``mean_nonneg,``full_normal,
    ``hzero_mono,``hzero_sub,``EulerData.shift,``EulerData.forest,``EulerData.unary,
    ``incident_zero,``nearby,``energy_norm,``matching_bound,``product_difference,``squeeze_bound]
  inspectOne ``squeeze_bound false estimate
    (independent ++ paper ++ control ++ [``small_edge,``one_small_edge,``joint_bound])
  inspectOne ``one_small_edge true [``Book2283,``ZeroCount,``EulerData,``Inertia,``Complexes]
    (independent ++ control ++ extra ++ [``Controlled,``Paid,``VolumeI,``Artin65,``Corollary65])
  inspectOne ``one_small_edge false (estimate ++ joint ++ convert ++ [``joint_bound,
    ``small_edge,``book_iff,``ZeroCount.count,``arch_total]) independent

end PaddingAudit

#print axioms second_gap
#check @second_gap
#print axioms Fixed.field
#check @Fixed.field
#print axioms Output.masses
#check @Output.masses
#print axioms endpoint_limits
#check @endpoint_limits
#print axioms Interpolate.trajectory
#check @Interpolate.trajectory
#print axioms rrallow
#check @rrallow
#print axioms Interpolate.four
#check @Interpolate.four
#print axioms direct
#check @direct
#print axioms book_iff
#check @book_iff
#print axioms corollary_iff
#check @corollary_iff
#print axioms corollary_padding
#check @corollary_padding
#print axioms second_gap_artin
#check @second_gap_artin
#print axioms selected_order
#check @selected_order
#print axioms order_free
#check @order_free
#print axioms Fixed.charges
#check @Fixed.charges
#print axioms Fixed.supported
#check @Fixed.supported
#print axioms Fixed.rim
#check @Fixed.rim
#print axioms Interpolate.width
#check @Interpolate.width
#print axioms first_from_volume
#check @first_from_volume
#print axioms cycle_volumeI
#check @cycle_volumeI
#print axioms cycle_artin65
#check @cycle_artin65
#print axioms triangle_volumeI
#check @triangle_volumeI
#print axioms cycle_book
#check @cycle_book
#print axioms triangle_book
#check @triangle_book
#print axioms cycle_corollary
#check @cycle_corollary
#print axioms triangle_corollary
#check @triangle_corollary
#print axioms Obstruction.counterexample
#check @Obstruction.counterexample
#print axioms Example.example_book
#check @Example.example_book
#print axioms Example.succeeds
#check @Example.succeeds
#print axioms Interpolate.full_lift
#check @Interpolate.full_lift
#print axioms Interpolate.quotient
#check @Interpolate.quotient
#print axioms Interpolate.moving
#check @Interpolate.moving
#print axioms two_end_trade
#check @two_end_trade
#print axioms pick_parts
#check @pick_parts
#print axioms joint_bound
#check @joint_bound
#print axioms matching_bound
#check @matching_bound
#print axioms bracket
#check @bracket
#print axioms squeeze_bound
#check @squeeze_bound
#print axioms small_edge
#check @small_edge
#print axioms one_small_edge
#check @one_small_edge

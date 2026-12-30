import Rings
import Lean.Util.CollectAxioms
open Quantitative

/-! Audits the kernel environment after import. The type-only pass starts
from every constant in the theorem signature and unfolds structures
(including their constructors). The proof pass includes proof terms.
The two are deliberately separate. -/
set_option autoImplicit false
open Lean Lean.Elab.Command
open SlotBridge ATG.Cycle ATG.Cycle.Fine ATG.Cycle.Fine.Analytic ATG.Cycle.Fine.Fields

namespace RingAudit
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

open RingPaper

set_option maxHeartbeats 0 in
run_cmd do
  -- The transitive closure of the complex analytic library itself uses
  -- real trigonometry. Reject an explicit cosine input to the example.
  let node ← getConstInfo ``Isolate.Source.mk
  for f in premises node.type do
    if f.getUsedConstants.contains ``Real.cos then throwError "Cosine in Source binder"
  logInfo "PASS DIRECT RingPaper.Isolate.Source.mk"
  let test := [``Control.outside,``GaussianControl.distinguishes,``Crossing.cross,
    ``Cells.Test.arbitrary,``Cells.Test.reverse,``AllPairs.Diagnostic.sample]
  let late := [``formula12,``formula13,``submultiplicative,``sharp_of_submul,``square_nonnegative,
    ``Phase.det_expansion,``Phase.necessary,``Phase.det_angle,``Phase.real_roots,``determinant,
    ``real_roots,``even_length,``odd_length,``Isolate.Source,``Isolate.wave_trace]
  let ans := [``traceSum,``T,``complexTerm,``complexTrace,``polar,``Manuscript,``Cells.Formula,
    ``Cells.cycle,``Cells.cycle_by_cone,``Renumber.OrderedManuscript,``equation_two,``equation_two_by_cone]
  let short := [``EulerData,``Fixed.padding,``Fixed.field,``Link.compare,``fromCuts,
    ``Cells.third,``Volume.laws,``Cells.printed,``Cells.trace_absolute]
  let given := [``ZeroCount,``separatedFormula,``Original,``Cells.WideLaw,``Cells.ForestLaw]
  let no := test ++ late ++ ans ++ short ++ [``Difference.all_boxes]
  let noLate := test ++ late ++ [``Difference.all_boxes,``SubsetInertia,``FrameInput,``OldTypes,``SameWeil,``Compatible]
  let upper := [``ZeroCount,``separatedFormula,``Original,``Cells.ForestLaw,``Cells.EffectiveLaw,
    ``SubsetInertia,``Book2283]
  for target in [``equation_two,``subtractive,``Renumber.cycle_in_order] do
    inspectOne target true (given ++ [``Book2283,``Cells.EffectiveLaw])
      (no ++ [``SubsetInertia,``Cells.SlotLaw,``Cells.UnitObject,``SameWeil]) true
  for target in [``equation_two_by_cone,``arithmetic_two,``triangle_two,``Renumber.cycle_in_order_by_cone] do
    inspectOne target true (given ++ [``Corollary65,``Cells.SlotLaw])
      (no ++ [``Cells.EffectiveLaw,``SubsetInertia,``SameWeil]) true
  inspectOne ``FrameInput true upper (no ++ [``Cells.UnitObject,``SameWeil])
  inspectOne ``Isolate.Source true [``Models.Continuation.mult,``Spectrum.fourier]
    ((no.erase ``Isolate.Source) ++ upper ++ [``quadratic,``RingPaper.shift,``Cells.chi,``waveWord])
  inspectOne ``OldTypes true [``Models.rep,``Models.Continuation.Λ,``Models.crit]
    (no ++ upper ++ [``SameWeil,``quadratic,``Spectrum.fourier,``Models.Continuation.mult])
  inspectOne ``SameWeil false [``quadratic,``liftSigned] (no ++ [``Cells.Divisor,``RingPaper.path])
  inspectOne ``SubsetInertia false [``Allowance,``Cells.widthsOf,``Cells.fees,``Gone,``AllPairs.key]
    (no ++ [``Cells.chi,``Cells.lambda,``Cells.poly,``Cells.circle,``degreeLength])
  inspectOne ``Manuscript false [``Cells.termAt,``Cells.poly,``T,``onZeros,``Paper.transform,``HasSum,
    ``Summable,``polar,``quadratic,``RingPaper.packetNorm,``RingPaper.path,``conv] (noLate ++ [``traceSum])
  inspectOne ``conv false [``lineConv,``rapid_line,``derivative_convolution,``weighted_bound] (ans ++ [``convolve])
  let prior := [``fromCuts,``Link.compare,``Fixed.padding,``Cells.third,``Cells.signed_delta,``Volume.laws]
  let spectrum := [``absolute_bound,``complex_absolute,``real_complexTrace,``trace_polar,``polar_hasSum,
    ``path_trace,``fourier_path,``fourier_conv,``finite_reverse,``rapid_line]
  inspectOne ``equation_two false (prior ++ spectrum ++ [``Cells.cycle]) (noLate ++ [``Cells.from_slot])
  inspectOne ``equation_two_by_cone false (prior ++ spectrum ++
    [``Cells.cycle_by_cone,``Cells.from_slot,``Cells.actual_slot,``direct]) noLate
  inspectOne ``triangle_two false (prior ++ spectrum ++ [``Cells.triangle_support]) noLate
  inspectOne ``subtractive false [``equation_two,``subtractive_correction,``trace_neg_all] noLate
  inspectOne ``Renumber.cycle_in_order false [``equation_two,``Renumber.pull_identity,``Renumber.poly_full,
    ``Renumber.pull_forest,``Renumber.pull_effective,``Renumber.on_iff] noLate
  inspectOne ``Renumber.reflect_order false [``term_backwards,``fourier_flip] (test ++ late ++ short)
  inspectOne ``Renumber.rotate_order false [``term_reroot] (test ++ late ++ short)
  for t in [``complex_absolute,``absolute_bound,``real_complexTrace,``trace_bound,``trace_polar,``two_paths,
      ``conv_integral,``mu_conv,``nu_conv,``fourier_conv,``fourier_flip,``conv_assoc,``admissible_iff] do
    inspectOne t false [``Signed] (noLate ++ short ++ [``Cells.Formula,``Cells.chi,``Manuscript])
  for t in [``formula12,``formula13,``even_bounds,``odd_length,``equation_one,``triangle_expansion,
      ``determinant,``real_roots,``Renumber.roots_in_order,``Renumber.square_in_order,``levels_by_types] do
    inspectOne t true upper no true
  inspectOne ``equation_one false (prior ++ [``square,``two_paths,``trace_polar]) (test ++ late)
  inspectOne ``triangle_expansion false (prior ++ [``RingPaper.triangle,``Cells.triangle_support,``trace_polar]) (test ++ late)
  inspectOne ``even_length false [``even_window,``even_collapse,``RingPaper.even_zero,``perfect_iff] (test ++ [``formula13])
  inspectOne ``odd_length false [``odd_window,``odd_collapse,``odd_zero,``perfect_iff] (test ++ [``formula13])
  let sq := prior ++ [``fourth_sum,``fourth_matches,``even_window,``even_collapse,``degree_nn]
  let sharp := sq ++ [``submultiplicative,``sharp_of_submul,``path_le,``polar_abs]
  let phase := [``Phase.det_expansion,``Phase.necessary,``Phase.choose_phase,``Phase.mat,``Phase.real_roots]
  inspectOne ``formula12 false sq (test ++ phase ++ [``formula13,``sharp_of_submul])
  inspectOne ``formula13 false sharp (test ++ phase ++ [``Isolate.Source,``determinant])
  inspectOne ``even_bounds false (sharp ++ [``even_length,``formula13]) (test ++ phase)
  inspectOne ``Phase.det_expansion false [``Phase.decompose,``Phase.exchange_value,``Phase.two_rotations]
    (ans ++ test ++ short ++ [``formula13])
  inspectOne ``determinant false (sharp ++ [``Phase.euler_det,``Phase.det_expansion,``formula13])
    (test ++ [``Phase.necessary,``Isolate.Source])
  inspectOne ``real_roots false (sharp ++ [``Phase.euler_roots,``Phase.det_factor,``Phase.real_roots,``Phase.hermitian,
    ``Phase.poleLine_width,``Cells.ignore_poles]) (test ++ [``Phase.necessary,``Isolate.Source])
  inspectOne ``Isolate.energy false [``Isolate.evaluate,``Isolate.node_card]
    (ans ++ test ++ short ++ [``formula13,``RingPaper.shift,``waveWord])
  inspectOne ``Isolate.wave_trace false [``Isolate.evaluate,``Isolate.node_card,``wave_term,``path_trace,``fourier_shift]
    (test ++ short ++ [``formula13,``Isolate.table_even,``Isolate.energy,``Manuscript])
  inspectOne ``Isolate.witnesses false (prior ++ [``Isolate.distinct,``Isolate.energy,``Isolate.wave_trace,``quadratic_shift])
    (test ++ phase ++ [``formula13])
  inspectOne ``Isolate.angle_jump false [``determinant,``Isolate.distinct] test
  inspectOne ``OldTypes.sameWeil true [``OldTypes,``Models.Continuation.Λ]
    (ans ++ short ++ test ++ [``SameWeil,``quadratic]) true
  let ext := [``OldTypes.order,``OldTypes.new_zero,``new_type,``schur_of_orth,``kernel_sum_zero,
    ``fourier_lift,``lift_mean,``OldTypes.reindex]
  inspectOne ``OldTypes.sameWeil false ext (ans ++ short ++ test)
  inspectOne ``OldTypes.trace_complex false (ext ++ [``path_trace,``path_lift])
    (short ++ test ++ [``OldTypes.sameWeil,``SameWeil,``Manuscript])
  inspectOne ``levels_by_types true [``OldTypes] [``SameWeil,``Compatible] true
  inspectOne ``levels_by_types false (prior ++ ext ++ [``levels,``Projection.matching,
    ``Projection.correction,``PlaceLift.degree_sum,``PlaceLift.finite_degree,``PlaceLift.arch_degree,
    ``OldTypes.trace_complex,``OldTypes.sameWeil]) (test ++ late)
  inspectOne ``Renumber.level_in_order false [``Renumber.up_relabel,``liftSigned,``levels,``Renumber.transport]
    (test ++ late ++ [``OldTypes])
  inspectOne ``GaussianControl.distinguishes false [``GaussianControl.noncompact,``GaussianControl.negative,
    ``convolve,``conv] (ans ++ short ++ late)
  inspectOne ``Difference.all_boxes true (given ++ [``Book2283,``Cells.EffectiveLaw])
    (no ++ [``Difference.trace_box]) true
  inspectOne ``Difference.all_boxes false [``equation_two,``Difference.top,``Difference.trace_box,
    ``Difference.same_outside,``MultilinearMap.map_sum] (noLate.erase ``Difference.all_boxes)
  inspectOne ``Difference.trace_box false [``Difference.top,``MultilinearMap.map_sum,
    ``MultilinearMap.map_smul_univ] (short ++ test ++ late ++ [``equation_two])
  spine ``RingPaper.Difference.all_boxes [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.ZeroCount,`ATG.Cycle.Fine.Fields.separatedFormula,
      `RimEuler.Cells.WideLaw,`RimEuler.Cells.ForestLaw,`RimEuler.Cells.circle,`SlotBridge.Original,`Quantitative.Book2283,
      `RimEuler.Cells.EffectiveLaw,`arrow]
  spine ``RingPaper.Manuscript [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`RimEuler.Cells.Diagram,
      `RimEuler.Cells.Divisor,`ATG.Cycle.Fine.Fields.Models.Continuation,`Real]
  spine ``RingPaper.equation_two [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.ZeroCount,`ATG.Cycle.Fine.Fields.separatedFormula,`RimEuler.Cells.WideLaw,`RimEuler.Cells.ForestLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle,`SlotBridge.Original,`Quantitative.Book2283,`RimEuler.Cells.EffectiveLaw]
  spine ``RingPaper.equation_two_by_cone [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.ZeroCount,`ATG.Cycle.Fine.Fields.separatedFormula,`RimEuler.Cells.WideLaw,`RimEuler.Cells.ForestLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle,`SlotBridge.Original,`Quantitative.Corollary65,`RimEuler.Cells.SlotLaw]
  spine ``RingPaper.arithmetic_two [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.ZeroCount,`ATG.Cycle.Fine.Fields.separatedFormula,`RimEuler.Cells.WideLaw,`RimEuler.Cells.ForestLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle,`SlotBridge.Original,`Quantitative.Corollary65,`RimEuler.Cells.SlotLaw,
      `RimEuler.Cells.UnitObject]
  spine ``RingPaper.triangle_two [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`ATG.Cycle.Fine.Fields.ZeroCount,
      `ATG.Cycle.Fine.Fields.separatedFormula,`RimEuler.Cells.Diagram,`RimEuler.Cells.WideLaw,`RimEuler.Cells.ForestLaw,`RimEuler.Cells.Divisor,
      `SlotBridge.Original,`Quantitative.Corollary65,`RimEuler.Cells.SlotLaw]
  spine ``RingPaper.subtractive [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.ZeroCount,`ATG.Cycle.Fine.Fields.separatedFormula,`RimEuler.Cells.WideLaw,`RimEuler.Cells.ForestLaw,
      `RimEuler.Cells.Divisor,`RimEuler.Cells.circle,`SlotBridge.Original,`Quantitative.Book2283,`RimEuler.Cells.EffectiveLaw,
      `arrow,`Eq]
  spine ``RingPaper.trace_eq [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `RimEuler.Cells.Divisor,`ATG.Cycle.Fine.Fields.ZeroCount]
  spine ``RingPaper.trace_polar [`sort,`sort,`Group,`Fintype,`Nat,
      `ATG.Cycle.Fine.Analytic.Spectrum,`arrow,`arrow]
  spine ``RingPaper.complex_absolute [`sort,`sort,`Group,`Fintype,`Nat,
      `ATG.Cycle.Fine.Analytic.Spectrum,`RingPaper.SquareSummable,`arrow]
  spine ``RingPaper.Renumber.cycle_in_order [`Nat,`Equiv.Perm,`sort,`sort,`Field,
      `NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,
      `ATG.Cycle.Fine.Fields.Models.Continuation,`RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.ZeroCount,`ATG.Cycle.Fine.Fields.separatedFormula,`RimEuler.Cells.WideLaw,
      `RimEuler.Cells.ForestLaw,`RimEuler.Cells.Divisor,`RingPaper.Renumber.OnCycle,`RingPaper.Renumber.CutInput,`Quantitative.Book2283,
      `RimEuler.Cells.EffectiveLaw]
  spine ``RingPaper.Renumber.cycle_in_order_by_cone [`Nat,`Equiv.Perm,`sort,`sort,`Field,
      `NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,
      `ATG.Cycle.Fine.Fields.Models.Continuation,`RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.ZeroCount,`ATG.Cycle.Fine.Fields.separatedFormula,`RimEuler.Cells.WideLaw,
      `RimEuler.Cells.ForestLaw,`RimEuler.Cells.Divisor,`RingPaper.Renumber.OnCycle,`RingPaper.Renumber.CutInput,`Quantitative.Corollary65,
      `RimEuler.Cells.SlotLaw]
  spine ``RingPaper.Renumber.arithmetic_in_order [`Nat,`Equiv.Perm,`sort,`sort,`Field,
      `NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,
      `ATG.Cycle.Fine.Fields.Models.Continuation,`RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Fields.ZeroCount,`ATG.Cycle.Fine.Fields.separatedFormula,`RimEuler.Cells.WideLaw,
      `RimEuler.Cells.ForestLaw,`RimEuler.Cells.Divisor,`RingPaper.Renumber.OnCycle,`RingPaper.Renumber.CutInput,`Quantitative.Corollary65,
      `RimEuler.Cells.SlotLaw,`RimEuler.Cells.UnitObject]
  spine ``RingPaper.Renumber.CutInput [`Nat,`Equiv.Perm,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`RimEuler.Cells.Diagram,`RimEuler.Cells.Divisor]
  spine ``RingPaper.Renumber.rotate_order [`Nat,`Equiv.Perm,`sort,`sort,`Field,
      `NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,
      `ATG.Cycle.Fine.Fields.Models.Continuation,`RimEuler.Cells.Diagram,`RimEuler.Cells.Divisor,`Real,`ATG.Cycle.Fine.Fields.ZeroCount,
      `RingPaper.Renumber.OrderedManuscript,`ATG.Cycle.Edge]
  spine ``RingPaper.Renumber.reflect_order [`Nat,`Equiv.Perm,`sort,`sort,`Field,
      `NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,
      `ATG.Cycle.Fine.Fields.Models.Continuation,`RimEuler.Cells.Diagram,`RimEuler.Cells.Divisor,`Real,`ATG.Cycle.Fine.Fields.ZeroCount,
      `RingPaper.Renumber.OrderedManuscript]
  spine ``RingPaper.Renumber.level_in_order [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Algebra,
      `Equiv.Perm,`RimEuler.Cells.Divisor,`RimEuler.Cells.Diagram,`RimEuler.Cells.Diagram,`RingPaper.FrameInput,
      `RingPaper.FrameInput,`RingPaper.Renumber.OnCycle,`RingPaper.SameWeil]
  spine ``RingPaper.Projection.mk [`sort,`sort,`Group,`Group,`MonoidHom,
      `ATG.Cycle.Fine.Level,`ATG.Cycle.Fine.Level,`Function.Surjective,`arrow,`arrow,
      `arrow]
  spine ``RingPaper.SameWeil [`sort,`sort,`sort,`sort,`Group,
      `Fintype,`Group,`Fintype,`MonoidHom,`ATG.Cycle.Fine.Analytic.Spectrum,
      `ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RingPaper.OldTypes.mk [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`sort,`sort,
      `Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`MonoidHom,`ATG.Cycle.Fine.Fields.Models.Continuation,`ATG.Cycle.Fine.Fields.Models.Continuation,`Function.Embedding,
      `arrow,`arrow,`arrow]
  spine ``RingPaper.levels [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Algebra,
      `RimEuler.Cells.Diagram,`RimEuler.Cells.Diagram,`RimEuler.Cells.Divisor,`RingPaper.FrameInput,`RingPaper.FrameInput,
      `RimEuler.Cells.circle,`RingPaper.SameWeil]
  spine ``RingPaper.levels_by_types [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`Algebra,
      `RimEuler.Cells.Diagram,`RimEuler.Cells.Diagram,`RimEuler.Cells.Divisor,`RingPaper.FrameInput,`RingPaper.FrameInput,
      `RimEuler.Cells.circle,`RingPaper.OldTypes]
  spine ``RingPaper.OldTypes.sameWeil [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`sort,
      `sort,`Field,`NumberField,`IsGalois,`NumberField.IsTotallyComplex,
      `Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`MonoidHom,`RingPaper.OldTypes,
      `Function.Surjective]
  spine ``RingPaper.OldTypes.trace_complex [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`MonoidHom,
      `RingPaper.OldTypes,`Function.Surjective,`arrow]
  spine ``RingPaper.new_occurrence_zero [`sort,`sort,`Field,`NumberField,`Fintype,
      `ATG.Cycle.Fine.Fields.Models,`sort,`sort,`Field,`NumberField,
      `Fintype,`ATG.Cycle.Fine.Fields.Models,`MonoidHom,`Function.Embedding,`arrow,
      `arrow,`IsGalois,`NumberField.IsTotallyComplex,`ATG.Cycle.Fine.Fields.Models.Continuation,`ATG.Cycle.Fine.Fields.Models.Continuation.Occurrence,
      `Not,`ATG.Cycle.Fine.Analytic.Signed]
  spine ``RingPaper.FrameInput.mk [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`RimEuler.Cells.Diagram,
      `ATG.Cycle.Fine.Fields.Models.Continuation,`RimEuler.AllPairs.Outside,`ATG.Cycle.Fine.Fields.separatedFormula,`ATG.Cycle.Fine.Fields.ZeroCount,`Quantitative.Book2283,
      `RingPaper.SubsetInertia,`RimEuler.Cells.ForestLaw,`RimEuler.Cells.EffectiveLaw,`SlotBridge.Original]
  spine ``RingPaper.FrameInput.ofSlot [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `RimEuler.Cells.Diagram,`RimEuler.AllPairs.Outside,`ATG.Cycle.Fine.Fields.separatedFormula,`ATG.Cycle.Fine.Fields.ZeroCount,`Quantitative.Corollary65,
      `RingPaper.SubsetInertia,`RimEuler.Cells.ForestLaw,`RimEuler.Cells.SlotLaw,`SlotBridge.Original]
  spine ``RingPaper.SubsetInertia [`Nat,`sort,`sort,`Group,`Fintype,
      `ATG.Cycle.Fine.Level,`MeasurableSpace,`RimEuler.Cells.Diagram,`ATG.Cycle.Fine.Analytic.Spectrum]
  spine ``RingPaper.equation_one [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`RimEuler.Cells.Diagram,
      `RimEuler.Cells.Divisor,`RingPaper.FrameInput,`RimEuler.Cells.circle,`RimEuler.Cells.UnitObject]
  spine ``RingPaper.triangle_expansion [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`RimEuler.Cells.Diagram,
      `RimEuler.Cells.Divisor,`RingPaper.FrameInput]
  spine ``RingPaper.square_nonnegative [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`RimEuler.Cells.Diagram,
      `RingPaper.FrameInput,`ATG.Cycle.Fine.Analytic.Signed,`ATG.Cycle.Fine.Analytic.Signed]
  spine ``RingPaper.formula12 [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`RimEuler.Cells.Diagram,
      `RingPaper.FrameInput,`RimEuler.Cells.UnitObject,`ATG.Cycle.Fine.Analytic.Signed,`ATG.Cycle.Fine.Analytic.Signed]
  spine ``RingPaper.submultiplicative [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,`RimEuler.Cells.Diagram,
      `RingPaper.FrameInput,`LT.lt,`ATG.Cycle.Fine.Analytic.Signed,`ATG.Cycle.Fine.Analytic.Signed]
  spine ``RingPaper.formula13 [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `RimEuler.Cells.Diagram,`RingPaper.FrameInput,`LT.lt,`arrow]
  spine ``RingPaper.sharp_of_submul [`Nat,`sort,`sort,`Group,`Fintype,
      `ATG.Cycle.Fine.Analytic.Spectrum,`RingPaper.SquareSummable,`arrow,`arrow]
  spine ``RingPaper.Phase.det_expansion [`Nat,`arrow,`arrow,`Real,`arrow]
  spine ``RingPaper.Phase.choose_phase [`Nat,`arrow,`Real,`arrow,`LE.le]
  spine ``RingPaper.Phase.real_roots [`Nat,`arrow,`Real,`arrow,`arrow,
      `Real,`arrow,`LE.le,`arrow,`LT.lt]
  spine ``RingPaper.determinant [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `RimEuler.Cells.Diagram,`RimEuler.Cells.Diagram,`RimEuler.Cells.Divisor,`RingPaper.FrameInput,`RimEuler.Cells.circle,
      `RingPaper.FrameInput,`LT.lt]
  spine ``RingPaper.real_roots [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `RimEuler.Cells.Diagram,`RimEuler.Cells.Diagram,`RimEuler.Cells.Divisor,`RingPaper.FrameInput,`RimEuler.Cells.circle,
      `RingPaper.FrameInput,`LT.lt,`arrow,`arrow,`LT.lt]
  spine ``RingPaper.even_length [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `RimEuler.Cells.Diagram,`RimEuler.Cells.Divisor,`Nat,`RingPaper.FrameInput,`RimEuler.Cells.circle,
      `Eq,`Eq]
  spine ``RingPaper.even_bounds [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `RimEuler.Cells.Diagram,`RimEuler.Cells.Diagram,`RimEuler.Cells.Divisor,`Nat,`RingPaper.FrameInput,
      `RimEuler.Cells.circle,`Eq,`Eq,`RingPaper.FrameInput,`LT.lt]
  spine ``RingPaper.odd_length [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      `RimEuler.Cells.Diagram,`RimEuler.Cells.Divisor,`Nat,`RingPaper.FrameInput,`RimEuler.Cells.circle,
      `Eq,`Eq]
  spine ``RingPaper.Isolate.Source.mk [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,.anonymous,
      `Real,`ATG.Cycle.Fine.Analytic.Signed,`LT.lt,`arrow,`Eq,
      `Eq,`Eq,`arrow,`arrow,`arrow]
  spine ``RingPaper.Isolate.energy [`sort,`sort,`Field,`NumberField,`IsGalois,
      `NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,.anonymous,
      `Real,`ATG.Cycle.Fine.Analytic.Signed,`RingPaper.Isolate.Source]
  spine ``RingPaper.Isolate.wave_trace [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      .anonymous,`Real,`ATG.Cycle.Fine.Analytic.Signed,`RingPaper.Isolate.Source,`Real]
  spine ``RingPaper.Isolate.table_even [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      .anonymous,`Real,`ATG.Cycle.Fine.Analytic.Signed,`RimEuler.Cells.Diagram,`RingPaper.Isolate.Source,
      `RingPaper.FrameInput,`RimEuler.Cells.UnitObject,`Real,`Nat,`Eq]
  spine ``RingPaper.Isolate.table_odd [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      .anonymous,`Real,`ATG.Cycle.Fine.Analytic.Signed,`RimEuler.Cells.Diagram,`RingPaper.Isolate.Source,
      `RingPaper.FrameInput,`RimEuler.Cells.UnitObject,`Real,`Eq]
  spine ``RingPaper.Isolate.witnesses [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      .anonymous,`Real,`RimEuler.Cells.Diagram,`Exists,`RingPaper.FrameInput,
      `RimEuler.Cells.UnitObject]
  spine ``RingPaper.Isolate.angle_jump [`Nat,`sort,`sort,`Field,`NumberField,
      `IsGalois,`NumberField.IsTotallyComplex,`Fintype,`ATG.Cycle.Fine.Fields.Models,`ATG.Cycle.Fine.Fields.Models.Continuation,
      .anonymous,`Real,`ATG.Cycle.Fine.Analytic.Signed,`RimEuler.Cells.Diagram,`RingPaper.Isolate.Source,
      `RingPaper.FrameInput,`RimEuler.Cells.UnitObject,`RimEuler.Cells.Diagram,`RingPaper.FrameInput,`LT.lt]

end RingAudit

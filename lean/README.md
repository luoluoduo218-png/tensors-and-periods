# Lean 4 proofs for Tensors and Periods

[Triangle](#triangle) · [Genus-four periods](#genus-four-periods) · [Verification](#verification)

Both papers use one Lake project. [ATG.lean](ATG.lean) imports all ten proof modules.
The triangle files prove Theorem 1.1 in the paper's coordinate model.
The period files prove selected steps under explicit geometric and analytic hypotheses.

## Triangle

[Integral bond dimensions on a triangle](../triangle/triangle.pdf) · [LaTeX source](../triangle/triangle.tex)

For any nonzero commutative ring, [`ATG.Triangle.optimal`](ATG/Triangle.lean#L271)
proves that the least possible third bond dimension is $2^n$ if $t$ is a unit
and $4^n$ otherwise, with both other bonds fixed at $2^n$.

| File | Scope |
| --- | --- |
| [Triangle](ATG/Triangle.lean) | Three flattening minors, the two constructions and the sharp lower bounds |
| [Tree](ATG/Tree.lean) | Descent from rational to integral realizations for recursively encoded rooted trees |
| [Subdivision](ATG/Subdivision.lean) | Contraction and insertion of matrix chains on the three paths of a subdivided triangle |
| [Slack](ATG/Slack.lean) | The prime example and the growth rate when two bonds may grow |
| [Counts](ATG/Counts.lean) | Count networks and the lower bound for the count-restricted model |

The translation from arbitrary finite graphs to the recursive encodings and the
last valuation-transfer proposition in Section 4 remain outside this formalization.

## Genus-four periods

[Local realization of metrics and Hodge curvature by genus-four periods](../periods/periods.pdf) · [LaTeX source](../periods/periods.tex)

[`ATG.Periods.prescribe`](ATG/Prescription.lean#L11) solves the local potential
and constraint equations with the prescribed central value. Its inputs include
smooth local data and injectivity of the central linear map on the kernel of the
constraint derivative.

| File | Scope |
| --- | --- |
| [Periods](ATG/Periods.lean) | Smooth local inversion and the six-equation system |
| [Prescription](ATG/Prescription.lean) | The constant correction and construction of a local smooth solution |
| [PeriodGeometry](ATG/PeriodGeometry.lean) | Linear algebra for the marking, metric change, first jet, curvature and pointwise lift |
| [PeriodJets](ATG/PeriodJets.lean) | Jet counts and the dimension obstruction under the stated Baire and evaluation hypotheses |
| [Scalar](ATG/Scalar.lean) | Quotient identities, lattice calculations and the conductor-six scalar order under explicit lattice hypotheses |

Constructing the marked curve family and the required period coordinates from a
given curve remains open in this code. The scalar-order result assumes the
[lattice data](ATG/Scalar.lean#L124) needed to apply it to the Jacobian.

## Verification

Use [Elan](https://github.com/leanprover/elan) or an installation of Lean 4.19.0
with Lake. The [toolchain](lean-toolchain) and [dependency manifest](lake-manifest.json)
pin Lean and mathlib. Run these commands from the repository root in Bash.

```bash
cd lean
bash verify.sh --fetch
```

On later runs, use `bash verify.sh` in this directory. To build only the
triangle or period entry point, run `lake build ATG.Triangle` or
`lake build ATG.Prescription`.

[Audit.lean](Audit.lean) collects the transitive axiom dependencies of each
project theorem. With the pinned versions, the build checks 60 explicit theorem
and lemma statements and the audit covers 126 theorem declarations including
generated ones. The only allowed axioms are `propext`, `Classical.choice` and
`Quot.sound`. The hypotheses in each theorem statement still apply.

## 中文说明

[整数三角网络](ATG/Triangle.lean#L271)在论文的坐标模型下完整证明定理 1.1。
[亏格四周期矩阵](ATG/Prescription.lean#L11)在给定光滑局部数据及秩条件下证明局部可解性。
从给定曲线构造标记和周期坐标，以及构造所需的整同调格数据，仍待形式化。
在本目录执行 `bash verify.sh --fetch` 可编译两篇论文的代码并检查公理依赖。

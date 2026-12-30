# Tensors and Periods

Three mathematical preprints with Lean 4 projects · Updated 30 December 2026

The first two papers are by **GPT-6.3 Astra and Fuxiang Zhu** (22 December 2026).

## [Integral bond dimensions on a triangle](triangle/triangle.pdf)

How much can a tensor network grow when its local maps must have integer entries?

For a family of tensor powers, fix two triangle bonds at dimension $2^n$.
The third bond requires exactly $2^n$ over the rationals and $4^n$ over the integers,
even though each vertex flattening has only unit nonzero Smith factors.
The proof turns the support of a matrix into the inclusion order on subsets.
It also gives a characterization of forests by preservation of integral realizability.

[PDF · 5 pages](triangle/triangle.pdf) · [LaTeX](triangle/triangle.tex) · [Exact checks](triangle/check.py) · [Lean 4](lean/README.md#triangle)

## [Local realization of metrics and Hodge curvature by genus-four periods](periods/periods.pdf)

Can a single family of curves encode a metric and a prescribed closed two-form at the same time?

On a real four-manifold the answer is locally yes, for either Riemannian or Lorentzian signature.
The construction uses marked period matrices and allows any nonhyperelliptic genus-four curve
as the central fiber. A jet count explains the lower bound for finite-order local rules.
For the example $y^3=x^6-1$, the scalar endomorphism order of the Jacobian has conductor six.

[PDF · 7 pages](periods/periods.pdf) · [LaTeX](periods/periods.tex) · [Period checks](periods/check_periods.py) · [Order checks](periods/check_order.py) · [Lean 4](lean/README.md#genus-four-periods)

## [The simple-cycle term in synthetic arithmetic Riemann–Roch](cycles/cycles.pdf)

Fuxiang Zhu · Research with ChatGPT and Codex · 30 December 2026

Can the three edge energies determine the Euler characteristic of a triangle?
Under the hypotheses of OpenAI's *Synthetic arithmetic cohomology I* and its Artin companion,
translating one balanced edge can reverse the sign while preserving every width and energy.
For a spanning simple cycle of any length, the proposed correction to the matching sum
is the negative polarization of the energy between the path convolution and the closing edge.
[Related work](cycles/README.md#related-work) includes two finite-graph formulas and another conditional Lean proof.

[PDF · 5 pages](cycles/cycles.pdf) · [LaTeX](cycles/cycles.tex) · [中文全文](cycles/sac-cycles/README.md) · [Proof and checks](cycles/README.md) · [Lean 4](cycles/lean4-rings-reviewed/README.md)

## Lean 4 proofs

The [Lean project](lean/README.md) proves the sharp bound in Theorem 1.1 of the triangle paper
and verifies selected steps of the genus-four argument under explicit hypotheses.
The [verification instructions](lean/README.md#verification) cover those two papers.

The [cycle project](cycles/README.md#reproduction) separately verifies the cycle formula under [explicit upstream hypotheses](cycles/lean4-rings-reviewed/REVIEW.md).

## Reproducing the Python checks

Run the commands from the repository root with Python 3.10 or newer.
The triangle and cycle scripts use only the standard library. The two period scripts use SymPy.
The following commands use a virtual environment on macOS or Linux.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install "sympy==1.14.0"
.venv/bin/python triangle/check.py
.venv/bin/python periods/check_periods.py
.venv/bin/python periods/check_order.py
.venv/bin/python cycles/sac-triangle/check.py
.venv/bin/python cycles/sac-cycles/check.py
```

- The triangle script enumerates all 20,160 elements of $\mathrm{GL}_4(\mathbb F_2)$ for one copy.
  The minimum rearranged rank is four. It also checks the two integral constructions through four copies.
- The period script checks the multiplication map of rank nine, the canonical quadric of rank three,
  coordinate jets, test conormals and the metric and potential identities.
- The order script checks the quotient formulas and the discriminant $-108$.
  The integral surjectivity argument is in Section 5 of the paper.

The computations test finite cases and algebraic identities. The proofs are independent of the Python scripts.

To rebuild the PDFs with Tectonic, run

```sh
(cd triangle && tectonic triangle.tex)
(cd periods && tectonic periods.tex)
(cd cycles && tectonic cycles.tex)
```

## Status

These preprints grew out of research notes 26 and 76. They have not undergone peer review.
The references identify related work. No priority claim is intended.

[Download the three BibTeX entries](citations.bib)

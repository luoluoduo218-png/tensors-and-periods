# Tensors and Periods

**GPT-6.3 Astra and Fuxiang Zhu**

Two independent mathematical preprints · Version 1 · 22 December 2026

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

## Lean 4 proofs

The [Lean project](lean/README.md) proves the sharp bound in Theorem 1.1 of the triangle paper
and verifies selected steps of the genus-four argument under explicit hypotheses.
The [verification instructions](lean/README.md#verification) cover both papers.

## Reproducing the Python checks

Run the commands from the repository root with Python 3.10 or newer.
The triangle script uses only the standard library. The other two scripts use SymPy.
The following commands use a virtual environment on macOS or Linux.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install "sympy==1.14.0"
.venv/bin/python triangle/check.py
.venv/bin/python periods/check_periods.py
.venv/bin/python periods/check_order.py
```

- The triangle script enumerates all 20,160 elements of $\mathrm{GL}_4(\mathbb F_2)$ for one copy.
  The minimum rearranged rank is four. It also checks the two integral constructions through four copies.
- The period script checks the multiplication map of rank nine, the canonical quadric of rank three,
  coordinate jets, test conormals and the metric and potential identities.
- The order script checks the quotient formulas and the discriminant $-108$.
  The integral surjectivity argument is in Section 5 of the paper.

The computations test finite cases and algebraic identities. Both papers contain proofs independent of the scripts.

To rebuild the PDFs with Tectonic, run

```sh
(cd triangle && tectonic triangle.tex)
(cd periods && tectonic periods.tex)
```

## Status

These preprints grew out of research notes 26 and 76. Each paper is self-contained.
Neither preprint has undergone peer review. The references identify related work and the authors make no claim of priority.

[Download the two BibTeX entries](citations.bib)

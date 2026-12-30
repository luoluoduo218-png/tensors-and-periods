# The simple-cycle term in synthetic arithmetic Riemann–Roch

Fuxiang Zhu · Research with ChatGPT and Codex · 30 December 2026 · Preprint

[English paper · 5 pages](cycles.pdf) · [LaTeX](cycles.tex) · [中文全文](sac-cycles/README.md) · [Lean 4](lean4-rings-reviewed/README.md) · [Assumptions](lean4-rings-reviewed/REVIEW.md)

## What does the triangle remember?

[Volume I](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L9459-L9486) of OpenAI's *Synthetic arithmetic cohomology* determines how the Euler characteristic changes under unary shifts. For a simple cycle the remaining constant can depend on the seams. The [upstream Lean statement](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/NumberTheory/BirchSwinnertonDyer/BSDSpec/SAC/StatementsSACMatching.lean#L53-L61) records this invariance in `MatchingFormulas.defect`.

The proposed answer uses the ordered product of spectral matrices. Let $p_i$ run from $i$ to $i+1$, let $z$ run from $1$ to $n$, and set $P=p_1*\cdots*p_{n-1}$ by group convolution. For signed seams the formula is

$$
\chi(D)=\lambda\left(\mathfrak m(D)-T_n\right),\qquad
T_n=\mathcal E(P+z)-\mathcal E(P)-\mathcal E(z).
$$

Here $\mathfrak m$ is the matching sum at the full adjusted widths and $\lambda$ is the rectangle normalization. Equivalently, sum the real part of $\operatorname{tr}(\widehat z^{*}\widehat p_{n-1}\cdots\widehat p_1)$ over the Artin zeros with analytic multiplicities. The absolute convergence statement is part of [the main theorem](lean4-rings-reviewed/Ring/Main.lean#L38).

On three axes with $\lambda=1$ and all widths zero, use [Volume I's isolated pair of zeros](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex#L8894-L8972) at $\pm\omega$ with multiplicity $m$. Translating the balanced closing profile by $s$ and restoring the widths leaves all energies equal to $m$. The result is $\chi=-2m\cos(\omega s)$. At $s=0$ this is negative, so neither zero nor $2m^{3/2}$ works in general. The [worked example](lean4-rings-reviewed/Ring/Rows.lean) also treats longer cycles.

## Related work

Two public preprints give finite-graph formulas that specialize to the same signed cycle term under their respective frame hypotheses.

- [Chunqing Liu and Chuyu Liu, Hexagon 2612.09483v1](https://hexagonmath.org/2612.09483v1), 27 December 2026. See [Theorem 1.2, (1.6) and (6.2)](https://hexagonmath.org/pdf/2612.09483v1#page=2) for the sum over disjoint cycles and the triangle specialization.
- [Kun He and Wenjie Jian, Hexagon 2612.10119v1](https://hexagonmath.org/2612.10119v1), 28 December 2026. See [Theorem 1.1 and the triangle calculation](https://github.com/yyxxddjj/math-preprints/tree/4a5547c/2026-12-sac-graph-riemann-roch) for their cycle weights.

For a spanning simple cycle, the covers in either expression consist of a matching with the unused vertices or the whole cycle. This gives the two terms above. Both preprints also use section quotients and positive interpolation. See [ALSTAKL's conditional Lean reduction](https://github.com/ALSTAKL/synthetic-cycle-proof/tree/f3fa727f33377cdde9a96a76776747ca330e0e92) for related formal work. We learned of these works during the publication search and make no claim of priority. The Lean project here treats the single-cycle case. It does not check either general-graph proof.

## What the formalization establishes

* [RingPaper.Review.audited](lean4-rings-reviewed/Ring/Review.lean#L92) derives equation (2) of the [original Chinese manuscript](sac-cycles/README.md) from the stated inputs. The English version numbers the same formula (1.1).
* The proof takes results from [Volume I](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Synthetic-arithmetic-cohomology-I-Construction-and-Riemann-Roch-December-25-2026/build/main.tex) and [Artin holomorphy and positive interpolation](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/Artin-holomorphy-and-positive-interpolation-December-25-2026/build/main.tex#L1874-L1903) as hypotheses. The [input table](lean4-rings-reviewed/SOURCES.md) and [audit](lean4-rings-reviewed/REVIEW.md) explain the mathematical interpretation. This is a conditional proof. The project does not build the entire upstream theory or verify the BSD conjecture.
* The nonzero packets must lie in a single spanning simple cycle, of any length $n\ge3$. Off-cycle seams with zero packets retain both endpoint masses. Nonzero chords and multiple interacting cycles are outside the theorem.
* The [revised local comparison](lean4-rings-reviewed/Slots/Payments.lean) keeps equal-time ramification charges. Only the auxiliary tests use separated half-lines. The original signed inputs require no separation. [General differences](lean4-rings-reviewed/Ring/AllBoxes.lean) follow after the main theorem.
* The [triangle calculation](sac-triangle/README.md), [earlier review](sac-triangle/audit.md) and [tensor connection](sac-triangle/triangle-tensor.md) give background. Use the revised Lean project for the precise assumptions. The [integral bond dimension paper](../triangle/triangle.pdf) is a separate result.

## Reproduction

From the repository root, use Python 3.10 or newer with assertions enabled.

~~~sh
python3 cycles/sac-triangle/check.py
python3 cycles/sac-cycles/check.py
(cd cycles && tectonic cycles.tex)
~~~

The Python checks exercise finite identities, including cycle lengths 3 through 12. The analytic and cohomological arguments are in the paper and the formal development.

The Lean project is independent of the other two papers' `lean/` directory. Use Lean 4.19.0 and the nine Git checkouts pinned by [lake-manifest.json](lean4-rings-reviewed/lake-manifest.json), including Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Point `LEAN` to the actual Lean executable and `PACKAGES` to an existing absolute `.lake/packages` path with matching dependencies and compiled libraries. Use new output directories for the reports.

~~~sh
cd cycles/lean4-rings-reviewed
shasum -a 256 -c project.sha256
python3 verify.py --lean "$LEAN" --packages "$PACKAGES" \
  --manuscript ../sac-cycles/README.md --mutations --jobs 4 \
  --reports ../verification-output
python3 review/check.py --lean "$LEAN" --packages "$PACKAGES" \
  --reports ../review-output
~~~

The scripts work offline. The optional `--references` check in [VERIFY.md](lean4-rings-reviewed/VERIFY.md) needs a local cache of the two upstream TeX files and Git tree metadata. The [reference log](lean4-rings-reviewed/report/references.log) records the revision and file hashes. The archived reports cover [338 modules and 5,868 kernel declarations](lean4-rings-reviewed/report/replay.log), with only `propext`, `Quot.sound` and `Classical.choice` in the axiom closure. The [additional audit](lean4-rings-reviewed/review/inspect.log) checks theorem parameters and structure fields. Kernel replay checks the deductions under the hypotheses. Whether each hypothesis correctly expresses its source is a separate mathematical question.

[Back to all papers](../README.md)

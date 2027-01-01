# Deterministic FPT Algorithms for Slice Rank and Exact Geometric Rank of Binary 3-Tensors

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25868432.svg)](https://doi.org/10.5281/zenodo.25868432)

This self-contained repository accompanies the paper *Deterministic FPT Algorithms for Slice Rank
and Exact Geometric Rank of Binary 3-Tensors* (`paper/main.tex`,
[Zenodo preprint DOI: 10.5281/zenodo.25870262](https://doi.org/10.5281/zenodo.25870262),
all versions: [10.5281/zenodo.25868432](https://doi.org/10.5281/zenodo.25868432)). It contains:

1. **`BinaryTensorFPT/`** — a Lean 4 (`v4.35.0` / Mathlib `v4.35.0`) formalization of the
   algebraic, probabilistic, and derandomization foundations with zero `sorry`, zero `admit`,
   zero custom axioms, and zero compiler warnings.
2. **`Verify.lean`** — a single referee-facing audit file that type-checks all 53 Table 1 Lean
   declarations, exhibits explicit non-degenerate finite witnesses (`unitForm2`, `unitTable2`),
   and runs `#print axioms` on all 57 audited declarations.
3. **`src/binary_tensor_fpt/`** — a pure Python standard-library reference implementation (zero
   external dependencies) of the deterministic vanishing-box extractor, its randomized companion,
   the contraction-profile lower bound, and the exact nested-cube geometric-rank decision
   procedure.
4. **`tests/verify_paper4a.py`** — a self-contained verification suite auditing 12,544 exhaustive
   small binary 3-tensors, canonical and sharp obstruction tensors, medium planted tensors under
   $`\mathrm{GL}_n(\mathbb{F}_2)`$ rebasing, side-28 / side-60 benchmarks, active-quotient
   compression (`_quotient`), large-budget ($`B > 12`$) $`\varepsilon`$-biased extraction,
   nonreduced characteristic-2 annihilators (Theorem 4.4), and Hilbert-function obstructions
   (Propositions 4.7 and 4.8).
5. **`paper/main.tex`** — the complete self-contained LaTeX manuscript, including full proofs of
   all algebraic-geometric and bit-complexity results alongside the Lean-vs.-paper provenance table.

## Main Results

Let $`T \colon E \times F \times G \to \mathbb{F}_2`$ be a trilinear form on finite-dimensional
$`\mathbb{F}_2`$-vector spaces with ambient dimension parameter $`N = \dim E + \dim F + \dim G + 2`$.

- **Main Theorem 1 (Deterministic FPT 2-Approximation for Binary Slice Rank).**
  Given $`T`$ and an integer $`b \ge 0`$, if $`\mathrm{SR}_{\mathbb{F}_2}(T) \le b`$, a deterministic
  algorithm running in $`2^{10b + O(\log^2(b+2))} + 2^{O(b)} N^{O(1)}`$ bit operations outputs an
  explicit vanishing box $`(X, Y, Z)`$ with $`T|_{X \times Y \times Z} = 0`$ and
  $`\mathrm{codim}\, X + \mathrm{codim}\, Y + \mathrm{codim}\, Z \le 2b`$
  (equivalently, a slice-rank decomposition of length at most $`2b`$). Every output is
  unconditionally sound, and a randomized companion achieves per-trial success probability at
  least $`2^{-9b}`$ in $`O(b N^{O(1)})`$ bit work.
- **Main Theorem 2 (Deterministic FPT Exact Geometric Rank over $`\mathbb{F}_2`$).**
  Given $`T`$ and an integer $`g \ge 0`$, a deterministic algorithm running in $`2^{O(g)} N^{O(1)}`$
  bit operations decides whether the Kopparty–Moshkovitz–Zuiddam geometric rank satisfies
  $`\mathrm{GR}(T) \ge g`$, and produces an explicit nested full-cube witness over an explicit
  finite extension $`\mathbb{F}_{2^D}`$ of degree $`D = O(g + \log N)`$ when $`\mathrm{GR}(T) \ge g`$.
  Computing $`\mathrm{GR}(T)`$ exactly takes $`2^{O(\mathrm{GR}(T))} N^{O(1)}`$ deterministic bit
  operations.
- **Supporting Theorem 3 (Elementary GIT-Free Lean 4 Mechanization).**
  For every binary 3-tensor $`T`$,
  $`\mathrm{GR}(T) \le \mathrm{SR}_{\mathbb{F}_2}(T) \le \lfloor \frac{5}{2}\,\mathrm{GR}(T) \rfloor`$.
  T. S. Tomar (December 2026, aiXiv:2612.07478 / Hexagon:2612.04554 and aiXiv:2612.07817 /
  Hexagon:2612.04849; Lean 4 formalization `doi:10.5281/zenodo.25457793`) proved
  $`\mathrm{SR}_{\mathbb{F}}(T) \le \lfloor \frac{5}{2}\,\mathrm{GR}(T) \rfloor`$ over every
  perfect field $`\mathbb{F}`$ via $`((k+1)/k)\,\mathrm{rk}_{G,\mathbb{F}}^{(k/2, 1, 1)}`$ at
  $`k = 4`$ on the Cohen–Moshkovitz tangent cover. We provide a self-contained, elementary Lean 4
  mechanization over $`\mathbb{F}_2`$ via generating-tuple derivations, direct Frobenius descent
  on uniquely minimizing weighted flags (without invoking GIT or Derksen's $`G`$-stable rank),
  and asymmetric $`(2, 1, 1)`$ threshold rounding.

See [PROVENANCE.md](PROVENANCE.md) for the exact theorem-by-theorem ledger distinguishing what
is kernel-checked in Lean 4 from what is proved on paper in `paper/main.tex`, and
[LITERATURE.md](LITERATURE.md) for positioning relative to Tomar (2026), Nunley (2026),
Lampert (2025), and Kopparty–Moshkovitz–Zuiddam (2023).

## Reproduction

```sh
# 1. Build the entire Lean 4 library (0 warnings, 0 sorry)
lake build

# 2. Run the referee audit and live #print axioms verification
lake env lean Verify.lean

# 3. Run the pure-stdlib Python verification suite and linter
PYTHONPATH=src python3 -B tests/verify_paper4a.py
ruff check src/ tests/

# 4. Compile the LaTeX manuscript (optional, requires pdflatex)
cd paper && pdflatex main.tex && pdflatex main.tex
```

## Directory Layout

- `BinaryTensorFPT/Prelude.lean` — minimal self-contained $`\mathbb{F}_2`$ linear algebra,
  vanishing boxes, slice-rank equivalence, and weighted-flag primitives.
- `BinaryTensorFPT/{BinaryBox,KernelSearch,TrialBounds,RankQuotient,BinarySampler,ShiftSampler,ShiftRoutes,DirectionSource,QuotientRoute}.lean`
  — slice-rank vanishing-box extraction, active-quotient compression, $`\varepsilon`$-biased
  translated rank sampling, and existential deterministic path-completeness/soundness (`ShiftRoutes.route`).
- `BinaryTensorFPT/Cubes.lean` — Vandermonde avoidance, abstract denominator-clearing trace and
  paired-duality separator helpers (the Gorenstein pairing isomorphism itself is proved on paper
  in Theorem 4.4), and bidegree matrix bounds for exact geometric rank.
- `BinaryTensorFPT/{Means,Geometric,Adapted,Descent,BoxDescent,Tuple,Generic,Asymmetric}.lean`
  — generating-tuple derivations, Frobenius descent, and the $`\lfloor \frac{5}{2}\,\mathrm{GR}(T) \rfloor`$
  upper bound.
- `src/binary_tensor_fpt/{gf2,extension,cubes,binary_box,api}.py` — pure-stdlib Python reference
  implementations.
- `tests/verify_paper4a.py` — exhaustive small-dimension, obstruction, rebasing, and benchmark
  verification suite.
- `paper/main.tex` — full manuscript.

## Authorship, AI-Assistance Disclosure, and License

- **Author:** Devin Fallak (`dmfallak@gmail.com`).
- **Preprint DOI:** [10.5281/zenodo.25870262](https://doi.org/10.5281/zenodo.25870262) (`v1.1.0`; all-versions concept DOI: [10.5281/zenodo.25868432](https://doi.org/10.5281/zenodo.25868432)).
- **AI-Assistance Disclosure:** Large language model coding and reasoning assistants were used
  under the author's direction for proof exploration, Lean 4 formalization, Python reference
  implementation, and manuscript drafting. All mechanized claims are kernel-checked by Lean 4
  (`lake build` and `lake env lean Verify.lean`, strictly standard axioms
  `[propext, Classical.choice, Quot.sound]`), all executable claims are verified by
  `tests/verify_paper4a.py`, and all written proofs have been audited by the author.
- **License:** Licensed under the Apache License, Version 2.0 (see [LICENSE](LICENSE)).

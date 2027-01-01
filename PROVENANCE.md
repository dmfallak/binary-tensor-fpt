# Verification Provenance Ledger

This document specifies the exact boundary between results kernel-checked in Lean 4
(`leanprover/lean4:v4.35.0`, Mathlib `v4.35.0`, relying strictly on the standard axioms
`[propext, Classical.choice, Quot.sound]`) and results proved on paper in `paper/main.tex`,
together with their reference Python implementations in `src/binary_tensor_fpt/`.

## 1. Theorem-by-Theorem Provenance Table

| Paper Result | Kernel-Checked in Lean 4 (`BinaryTensorFPT`) | Written Paper Proof (`paper/main.tex`) | Reference Python (`binary_tensor_fpt`) |
| --- | --- | --- | --- |
| **Main Theorem 1: Deterministic FPT 2-approximation for $\mathrm{SR}_{\mathbb F_2}(T) \le b$** | `RankQuotient.{preserve, retained_generated, dimension, child, restore}` (low-rank retention, active-quotient bound `limit b = b + 2b²(b+1)`, restriction, and lifting).<br>`BinaryBox.{translated_hit, useful}` (in `ShiftSampler.lean`: $\varepsilon$-biased translated rank hit).<br>`BinaryBox.curve_bias` (in `BinarySampler.lean`) and `ShiftRoutes.{bias, size, source}` (in `DirectionSource.lean`: Vandermonde-dual $\varepsilon$-biased direction set).<br>`ShiftRoutes.{complete, sound, short, binary}` (completeness, unconditional soundness, $B \le 32$ rank-frame step, and deterministic branching predicate `route`).<br>`QuotientRoute.{splitting_exists, radical_exists, binary, direction_card_bound, binary_exists}` (composed quotient-plus-route theorem and ambient-dimension-free direction cardinality bound). | Section 3: deterministic $2^{\frac{70}{3}b + O(\log^2(b+2))} + 2^{O(b)} N^{O(1)}$ bit-operation complexity bound (basis-exchange retention cost, Rabin irreducibility search for $\mathbb F_{2^h}$, geometric decrease of genuine branches yielding $O(\log(b+2))$ steps of total budget $\le 32b$, tree-size bound including the $B \le 32$ base case), and correspondence of the executable DFS stack with `ShiftRoutes.route`. | `binary_box`, `check_box` in `binary_tensor_fpt/binary_box.py` (re-exported by `binary_tensor_fpt`). |
| **Randomized $2^{-9b}$ Companion and Contraction-Rank Lower Bound** | `BinaryBox.{rank_pair, rectangle, many, profile}` (rank-pair inequality, $4\times$ mean rectangle bound, $1/7$-density, adaptive contraction-profile lower bound).<br>`BinaryBox.{chance, success, sound}` (in `KernelSearch.lean`: recursive rational success probability $\ge 2^{-9b}$ and unconditional soundness).<br>`TrialBounds.{ordinary_le, amplify, ordinary_miss}` (independent trial repetition bound). | Section 3.1: correspondence between `BinaryBox.chance` and randomized trials running in $O(b N^4)$ bit operations per trial. | `binary_box(..., rng=..., trials=...)`, `rank_profiles`, `profile_bound`. |
| **Main Theorem 2: Deterministic $2^{O(g)} N^{O(1)}$ Exact Geometric Rank $\mathrm{GR}(T)$ over $\mathbb F_2$** | `Cubes.{hits, avoid, choose, three}` (Vandermonde subspace-avoidance bounds).<br>`Cubes.{trace_witness, separator, loss}` (denominator-clearing trace nonvanishing, graded-duality zero-divisor separator, and linear-map rank drop).<br>`Cubes.{array_size, log_bound}` (bidegree matrix size $\binom{j+p}{p+1}\binom{j+q}{q+1} \le 2^{3j}$ and power-of-two degree bound). | Section 4: (i) Bézout $2^{j-1}$ component count for $j - 1$ regular quadrics and 3-slot backtracking-free greedy cube extension; (ii) zero-divisor degree bound $R = \sum (d_i - 1)$ over $\overline{\mathbb F}_2$ for possibly nonreduced complete intersections via simultaneous homogeneous Noether normalization, separable projection in characteristic 2, graded Artinian Gorenstein socle duality, and degree-0 field trace; (iii) bigraded Koszul Hilbert-function test in degree $j + 1$; (iv) deterministic $2^{O(g)} N^{O(1)}$ bit complexity over quadratic extension towers. | Pure heuristic-free `exact_geometric_at_least`, `exact_geometric_rank`, `nested_cube_witness` in `binary_tensor_fpt/api.py`, calling only `cubes.full_frame` and `extension.working_field`. |
| **Supporting Theorem 3: Independent Elementary Proof of $\mathrm{GR}(T) \le \mathrm{SR}_{\mathbb F_2}(T) \le \lfloor \frac{5}{2} \mathrm{GR}(T) \rfloor$** | `Geometric.{differentiate, tangent}` (trilinear Leibniz identity and tangent vanishing).<br>`Adapted.{simultaneous, fixed_pivot, descent}` (simultaneous adapted bases and minimal-support Frobenius descent).<br>`Descent.{minimum, unique, common_minimum}` (existence, uniqueness, and binary descent of squared-norm tie-broken weighted-flag minima).<br>`BoxDescent.binary_box` (factor-$3/2$ binary rounding of an extension box).<br>`Tuple.{dimension, tangent_box, attainment, comparison}` (in `Tuple.lean` and `Generic.lean`: $\dim \mathrm{Der}_{\mathbb F_2}(K, K) = \mathrm{trdeg}_{\mathbb F_2}(K)$ via Mac Lane separating transcendence basis, infimum attainment, and `Tuple.rank T ≤ SR_{F2}(T) ≤ 3 · Tuple.rank T`).<br>`Asymmetric.comparison` (asymmetric $(2, 1, 1)$ weighted-flag rounding giving `Tuple.rank T ≤ SR_{F2}(T) ≤ ⌊5/2 · Tuple.rank T⌋`). | Section 5: (i) identification of `Tuple.rank T` with the Kopparty–Moshkovitz–Zuiddam geometric rank $\mathrm{GR}(T) = \mathrm{codim}_{\overline{\mathbb F}_2}\{(x, y) : T(x, y, -) = 0\}$ via Hilbert-function invariance and Krull dimension of minor ideals $I_{s+1}(M_1(x))$; (ii) equivalence of minimal vanishing-box cost (`SliceRankBounds`) with textbook slice rank $\mathrm{SR}_{\mathbb F_2}(T)$; (iii) marginal-threshold optimality showing weighted-flag rounding cannot beat factor $5/2$. | Cross-checked against exact slice rank and independent Buchberger-criterion ideal height on 12,544 exhaustive small tables and 54 random 3D/4D tensors in `tests/verify_paper4a.py`. |

## 2. Mechanized Audit Target

All 27 headline declarations, explicit non-degenerate witnesses (`unitForm2` with
`Feasible unitForm2 ⊤ ⊤ ⊤ 2` and `¬ Feasible unitForm2 ⊤ ⊤ ⊤ 1`, instantiating
`QuotientRoute.binary_exists`, plus the matching table `unitTable2` linked by `unitForm2_eval`
and instantiating `Asymmetric.comparison` as
`SliceRankBounds (Geometric.trilinear (K := F2) unitTable2) (Tuple.rank unitTable2) (5 * Tuple.rank unitTable2 / 2)`),
and live `#print axioms` checks on all 31 audited declarations are executed by:

```sh
lake build
lake env lean Verify.lean
```

Every audited declaration depends strictly on `[propext, Classical.choice, Quot.sound]`, with
zero `sorry`, zero `admit`, zero `native_decide`, and zero compiler warnings.

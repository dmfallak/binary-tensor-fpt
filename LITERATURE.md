# Literature Context

This bibliography summarizes the primary papers in tensor rank, algebraic geometry,
derandomization, and commutative algebra underlying the standalone binary 3-tensor results in
this repository.

## 1. Slice Rank and Geometric Rank of Three-Way Tensors

- **T. Tao (2016),** *A symmetric formulation of the Croot–Lev–Pach–Ellenberg–Gijswijt capset
  bound*, blog post; and **J. Blasiak, T. Church, H. Cohn, J. A. Grochow, E. Naslund,
  W. F. Sawin, and C. Umans (2017),** *On cap sets and the group-theoretic approach to matrix
  multiplication*, Discrete Analysis 2017:3.
  Introduces slice rank $`\mathrm{SR}_{\mathbb{F}}(T)`$ for $`k`$-tensors over a field $`\mathbb{F}`$
  and characterizes $`\mathrm{SR}_{\mathbb{F}}(T)`$ for $`3`$-tensors via minimal-codimension
  vanishing boxes $`(X, Y, Z)`$ with $`T|_{X \times Y \times Z} = 0`$.
- **S. Kopparty, G. Moshkovitz, and J. Zuiddam (2023),** *Geometric rank of tensors and subrank
  of matrix multiplication*, Discrete Analysis 2023:1 (arXiv:2002.09472).
  Introduces geometric rank $`\mathrm{GR}(T) = \mathrm{codim}_{\overline{\mathbb{F}}} \{(x, y) : T(x, y, -) = 0\}`$
  over an algebraically closed field and establishes its
  monotonicity, additivity, and comparison with slice rank and subrank.
- **A. Cohen and G. Moshkovitz (2022),** *Structure vs. randomness for bilinear maps*,
  Discrete Analysis 2022:12, 21 pp. (arXiv:2102.04657).
  Connects contraction-rank / analytic-rank distributions of bilinear and trilinear maps over
  finite fields (including $`\mathbb{F}_2`$) to slice and geometric rank, and introduces the
  tangent-space vanishing cover used in Section 5.2.
- **A. Lampert (2025),** *Slice rank and analytic rank for trilinear forms*,
  Discrete Analysis 2025:25, 6 pp. (arXiv:2404.19704).
  Gives an elementary proof of the linear upper bound on slice rank in terms of analytic rank
  for trilinear forms over finite fields.
- **T. S. Tomar (December 2026),** *Analytic, geometric, and slice rank of 3-tensors:
  realisable oscillation patterns, cyclic-arc simplex tensors, and weighted $`G`$-stable rank
  rounding*, aiXiv:2612.07478 / Hexagon:2612.04554 (with Lean 4 formalization
  `doi:10.5281/zenodo.25457793`); and *Higher-order slice-rank stability,
  weighted $`G`$-stable rank rounding, non-commutative rank, and complete classification of
  geometric rank $`\le 3`$ tensors*, aiXiv:2612.07817 / Hexagon:2612.04849.
  Proves $`\mathrm{SR}_{\mathbb{F}}(T) \le \lfloor \frac{5}{2} \mathrm{GR}(T) \rfloor`$ over
  every perfect field $`\mathbb{F}`$ (including $`\mathbb{F}_2`$) via
  $`((k+1)/k)\,\mathrm{rk}_{G,\mathbb{F}}^{(k/2, 1, 1)}`$ at $`k = 4`$ on the Cohen–Moshkovitz
  tangent cover. Our `BinaryTensorFPT.Asymmetric` and `BinaryTensorFPT.Descent` modules provide a
  self-contained, elementary, GIT-free Lean 4 mechanization over $`\mathbb{F}_2`$ via
  generating-tuple derivations, direct Frobenius descent on uniquely minimizing weighted flags
  (without invoking GIT or Derksen's $`G`$-stable rank), and asymmetric $`(2, 1, 1)`$ threshold
  rounding.
- **J. Nunley (December 2026),** *Approximating slice rank with certificates and matching
  Unique Games hardness*, Hexagon:2612.04434.
  Establishes a deterministic polynomial-time $`d/2`$-approximation with checkable lower-bound
  certificates for rational $`d`$-tensors (valid even over $`\mathbb{C}`$), matching
  Unique-Games hardness, and unconditional NP-hardness of approximating slice rank below factor
  $`7/6`$ for fixed order $`d \ge 3`$, complementing our deterministic
  $`2^{10b + O(\log^2(b+2))} + 2^{O(b)} N^{O(1)}`$ constructive 2-approximation for
  $`\mathrm{SR}_{\mathbb{F}_2}(T) \le b`$ and deterministic $`2^{O(g)} N^{O(1)}`$ exact
  computation of $`\mathrm{GR}(T)`$ over $`\mathbb{F}_2`$.

## 2. Small-Bias Sampling and Finite-Field Construction

- **J. Naor and M. Naor (1993),** *Small-bias probability spaces: efficient constructions and
  applications*, SIAM Journal on Computing 22(4): 838–856; and **N. Alon, O. Goldreich,
  J. Håstad, and R. Peralta (1992),** *Simple constructions of almost $`k`$-wise independent random
  variables*, Random Structures & Algorithms 3(3): 289–304.
  Provides the Vandermonde-dual / power-curve $`\varepsilon`$-biased sample spaces over
  $`\mathbb{F}_{2^h}`$ used in `BinaryTensorFPT.BinarySampler` and `BinaryTensorFPT.DirectionSource`
  to derandomize translated rank sampling.
- **M. O. Rabin (1980),** *Probabilistic algorithms in finite fields*, SIAM Journal on Computing
  9(2): 273–280; and **V. Shoup (1990),** *New algorithms for finding irreducible polynomials
  over finite fields*, Mathematics of Computation 54(189): 435–447.
  Underpins deterministic small-degree irreducible polynomial verification over $`\mathbb{F}_2`$
  and explicit extension towers for the working fields in Sections 3 and 4.

## 3. Commutative Algebra and Algebraic Geometry in Characteristic 2

- **S. Mac Lane (1939),** *Modular fields, I. Separating transcendence bases*, Duke Mathematical
  Journal 5(2): 372–393.
  Guarantees a separating transcendence basis for every finitely generated extension of the
  perfect field $`\mathbb{F}_2`$, yielding $`\dim_K \mathrm{Der}_{\mathbb{F}_2}(K, K) = \mathrm{trdeg}_{\mathbb{F}_2}(K)`$
  in `BinaryTensorFPT.Generic`.
- **D. Eisenbud (1995),** *Commutative Algebra with a View Toward Algebraic Geometry*, Graduate
  Texts in Mathematics 150, Springer; and **H. Matsumura (1986),** *Commutative Ring Theory*,
  Cambridge University Press.
  Standard references for regular sequences, Koszul complexes, homogeneous Noether normalization,
  faithful flatness, and Artinian Gorenstein socle duality used in the written zero-divisor
  degree bound and geometric-rank identification proofs.
- **W. Fulton (1998),** *Intersection Theory*, 2nd edition, Springer.
  Refined Bézout theorem bounding the number of irreducible components of a complete
  intersection of $`j - 1`$ quadrics by $`2^{j-1}`$.

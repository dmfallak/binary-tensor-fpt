"""Self-contained verification suite for the binary_tensor_fpt reference package.

Cross-checks (using Python's standard library only):
1. Pure nested-cube `exact_geometric_rank`, `exact_geometric_at_least`, and
   `nested_cube_witness` against an independent Buchberger-criterion ideal-height
   oracle (`_incidence`) across all 12,544 small binary tables, canonical tensors,
   nonreduced and nonbinary-continuation prefixes, sharp degree-(j+1) zero-divisor
   cubes, and random 3D/4D tensors under GL_n(F_2) rebasing and dual frames.
2. Deterministic `binary_box` <= 2b vanishing-box extraction, randomized companion
   `binary_box(..., rng=..., trials=...)`, `check_box` verification, `profile_bound`
   contraction-rank lower bounds, and the inequality
       GR(T) <= SR_{F_2}(T) <= floor(5/2 * GR(T)).
3. Medium rectangular planted-box instances and larger benchmarks: dense side 28
   (exact SR = 28) and planted side 60 with h = 6 (exact SR = 18, [6, 6, 6] planes)
   across standard, random invertible, dual, and full-slice frames.
"""
from __future__ import annotations

from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random

from binary_tensor_fpt import (
    binary_box,
    check_box,
    exact_geometric_at_least,
    exact_geometric_rank,
    nested_cube_witness,
    profile_bound,
    rank_profiles,
)
from binary_tensor_fpt.binary_box import _limit, _Node, _pencils, _quotient
from binary_tensor_fpt.binary_box import _restrict as _restrict_binary
from binary_tensor_fpt.cubes import _binary_rank, _concise, _regular_step, _restrict
from binary_tensor_fpt.cubes import _codimension as _koszul_dim
from binary_tensor_fpt.gf2 import (
    _polymod,
    _small_bias,
    bits,
    combine,
    ev,
    field_modulus,
    independent,
    random_invertible_pair,
    reduced,
    transpose,
    units,
)

# --- Independent small-dimension oracles (Buchberger height & exact SR) ---


def _times(poly, mon):
    return {tuple(sorted(term + mon)) for term in poly}


def _difference(a, b):
    out = list(a)
    for i in b:
        if i in out:
            out.remove(i)
    return tuple(out)


def _cover(sets):
    if not sets:
        return 0
    edge = min(sets, key=len)
    return 1 + min(_cover([s for s in sets if i not in s]) for i in edge)


def _insert(basis, p):
    while p:
        head = max(p)
        for mon, poly in basis:
            if len(mon) > len(head):
                continue
            rest = _difference(head, mon)
            if len(rest) + len(mon) == len(head):
                p ^= _times(poly, rest)
                break
        else:
            basis.append((head, p))
            return


def _codimension(polys):
    basis = []
    for p in polys:
        _insert(basis, set(p))
    for j, (a, f) in enumerate(basis):
        for i in range(j):
            b, g = basis[i]
            if not set(a).isdisjoint(b):
                _insert(basis, _times(f, _difference(b, a)) ^ _times(g, _difference(a, b)))
    return _cover([frozenset(a) for a, _ in basis])


def _incidence(table, d):
    a = len(table)
    equations = [set() for _ in range(d)]
    for i, row in enumerate(table):
        for j, value in enumerate(row):
            for k in bits(value):
                equations[k].add((i, a + j))
    return _codimension(equations)


def _spaces(d):
    for k in range(d + 1):
        for pivots in combinations(range(d), k):
            free = [
                (i, j)
                for i, p in enumerate(pivots)
                for j in range(p + 1, d)
                if j not in pivots
            ]
            for mask in range(1 << len(free)):
                space = [1 << p for p in pivots]
                for bit in bits(mask):
                    i, j = free[bit]
                    space[i] |= 1 << j
                yield space


def _products(entries, m, n):
    return [
        [combine([combine(entries[i * n : (i + 1) * n], y) for i in range(m)], x) for y in range(1 << n)]
        for x in range(1 << m)
    ]


def _exact_slice_rank(table):
    m, n = len(table), len(table[0])
    values = _products([v for row in table for v in row], m, n)
    return min(
        m + n - len(u) - len(w) + len(independent(values[i][j] for i in u for j in w))
        for u in _spaces(m)
        for w in _spaces(n)
    )


# --- Tensor generators & coordinate-change helpers ---


def _matrices(ops, n):
    return [tuple(tuple((v >> j) & 1 for j in range(n)) for v in row) for row in ops]


def _move(rows, a, b, c):
    values = list(zip(*rows, strict=True))
    return [
        [combine(transpose(c, len(c)), combine([combine(row, x) for row in values], y)) for y in b]
        for x in a
    ]


def _mixed(j, split):
    t = [[int(i == k) << k for k in range(j)] for i in range(j - 1)]
    t.append(
        [1 << (j - 1)] * split
        + [0] * (j - 1 - split)
        + [sum(1 << i for i in range(split, j - 1))]
    )
    return t


def _dense(n):
    rng = Random(71)
    return [[rng.getrandbits(n) for _ in range(n)] for _ in range(n)]


def _planted_benchmark(d, h, seed):
    rng = Random(seed)
    f = field_modulus(d)
    large = [[_polymod(1 << (i + j), f) for j in range(d)] for i in range(d - 1)]
    extra = [rng.getrandbits(d) for _ in range(d)]
    assert len(independent([sum(x << (i * d) for i, x in enumerate(t)) for t in [*large, extra]])) == d
    small = [[rng.getrandbits(d if i < h or j < h else h) for j in range(d)] for i in range(d)]
    return small


def _full_slice_frame(ops, d, rng):
    cols = list(zip(*ops, strict=True))
    basis = []
    for _ in range(120 * d):
        v = rng.getrandbits(d)
        if len(independent([*basis, v])) > len(basis) and len(
            independent(combine(a, v) for a in cols)
        ) == d:
            basis.append(v)
            if len(basis) == d:
                return basis
    raise AssertionError("failed to find a full-slice coordinate frame")


def _tuple_key(rows, u):
    return sum(ev(row, u) << i for i, row in enumerate(rows))


def _verify_cube_witness(table, last, g):
    if g == 0:
        assert not exact_geometric_at_least(table, last, 1)
        return
    witness = nested_cube_witness(table, last, g)
    assert witness is not None
    frame, field = witness
    for j in range(1, g + 1):
        part = _matrices(table, last)
        for basis in frame:
            part = _restrict(part, basis[:j], field)
        assert _concise(part, field) and _regular_step(part, field)
    cap = min(len(table), len(table[0]) if table else 0, last)
    if g < cap:
        assert nested_cube_witness(table, last, g + 1) is None


# --- Main verification suites ---


def verify_small_exhaustive():
    rng = Random(4001)
    count = 0
    for a, b, c in ((2, 2, 2), (2, 2, 3), (2, 3, 2), (3, 2, 2)):
        for raw in product(range(1 << c), repeat=a * b):
            t = [raw[i : i + b] for i in range(0, a * b, b)]
            g = _incidence(t, c)
            r = _exact_slice_rank(t)
            assert exact_geometric_rank(t, c) == g
            assert g <= r <= (5 * g) // 2
            box = binary_box(t, c, r)
            assert box is not None and check_box(t, c, box)
            assert r <= sum(map(len, box)) <= 2 * r
            if count % 257 == 0:
                _verify_cube_witness(t, c, g)
                rbox = binary_box(t, c, r, rng=rng, trials=256)
                assert rbox is not None and check_box(t, c, rbox)
                assert r <= sum(map(len, rbox)) <= 2 * r
            if r > 0:
                assert profile_bound(rank_profiles(t, c, 3)) <= r
            count += 1
    assert count == 12544
    for a, b, c in ((0, 3, 2), (3, 0, 2), (3, 2, 0)):
        t = [[0] * b for _ in range(a)]
        assert exact_geometric_rank(t, c, width=b) == 0
        assert binary_box(t, c, 0, width=b) == ([], [], [])
    print(f"[PASS] {count} exhaustive small tables: exact GR, SR <= floor(5*GR/2), and <= 2b boxes")


def verify_canonical_and_obstruction_tensors():
    rng = Random(4041)
    # 2x2 matrix multiplication tensor: GR = 3, SR = 4
    mm2 = [
        [(1 << ((i // 2) * 2 + j % 2)) if i % 2 == j // 2 else 0 for j in range(4)]
        for i in range(4)
    ]
    assert exact_geometric_rank(mm2, 4) == 3
    assert _incidence(mm2, 4) == 3
    assert _exact_slice_rank(mm2) == 4
    _verify_cube_witness(mm2, 4, 3)
    mm2_box = binary_box(mm2, 4, 4)
    assert mm2_box is not None and check_box(mm2, 4, mm2_box) and 4 <= sum(map(len, mm2_box)) <= 8

    # 3D alternating volume tensor (T(e_i, e_j, e_k) = 1 iff {i,j,k} = {0,1,2}): GR = 2, SR = 3
    vol = [[0, 4, 2], [4, 0, 1], [2, 1, 0]]
    assert exact_geometric_rank(vol, 3) == 2
    assert _incidence(vol, 3) == 2
    assert _exact_slice_rank(vol) == 3
    _verify_cube_witness(vol, 3, 2)
    vol_box = binary_box(vol, 3, 3)
    assert vol_box is not None and check_box(vol, 3, vol_box) and 3 <= sum(map(len, vol_box)) <= 6

    # Nonbinary-continuation tensor & nonreduced prefixes
    nonbin = [[1, 0, 0], [0, 2, 0], [0, 4, 1], [2, 4, 0]]
    assert exact_geometric_rank(nonbin, 3) == 3
    _verify_cube_witness(nonbin, 3, 3)
    for t, expected_g in (
        ([[1, 2, 0], [2, 0, 0], [4, 0, 0]], 2),
        ([[1, 2, 0], [2, 0, 0], [0, 0, 4]], 3),
    ):
        assert exact_geometric_rank(t, 3) == expected_g == _incidence(t, 3)
        _verify_cube_witness(t, 3, expected_g)

    # Sharp degree-(j+1) zero-divisor cubes through side 5
    for j in range(3, 6):
        for s in range(1, j - 1):
            t = _mixed(j, s)
            assert exact_geometric_rank(t, j) == j - 1
            assert not exact_geometric_at_least(t, j, j)
            t[-1][-1] ^= 1 << (j - 1)
            assert exact_geometric_rank(t, j) == j
            _verify_cube_witness(t, j, j)

    # Random 3x3x3, 3x4x4, 4x4x4 tensors + GL basis changes & dual frames
    checked = 0
    for m, n, d in ((3, 3, 3), (3, 4, 4), (4, 4, 4)):
        for i in range(18):
            t = [
                [rng.getrandbits(d) if i % 2 or not rng.randrange(3) else 0 for _ in range(n)]
                for _ in range(m)
            ]
            g = _incidence(t, d)
            r = _exact_slice_rank(t)
            assert exact_geometric_rank(t, d) == g
            assert g <= r <= (5 * g) // 2
            box = binary_box(t, d, r)
            assert box is not None and check_box(t, d, box) and r <= sum(map(len, box)) <= 2 * r
            if i % 3 == 0:
                for axes in zip(*(random_invertible_pair(u, rng) for u in (m, n, d)), strict=True):
                    moved = _move(t, *axes)
                    assert exact_geometric_rank(moved, d) == g
                    mbox = binary_box(moved, d, r)
                    assert mbox is not None and check_box(moved, d, mbox)
                    assert r <= sum(map(len, mbox)) <= 2 * r
            checked += 1
    print(f"[PASS] canonical, sharp degree-(j+1), and {checked} random 3D/4D tensors under GL_n(F_2) rebasing")


def verify_medium_and_benchmark_extraction():
    rng = Random(413)
    for d in range(3, 6):
        t = _dense(d)
        assert exact_geometric_rank(t, d) == d
        box = binary_box(t, d, d)
        assert box is not None and check_box(t, d, box) and sum(map(len, box)) == d

    planted = 0
    for dims, costs in (
        ((12, 14, 15), (2, 1, 2)),
        ((18, 20, 22), (1, 3, 2)),
        ((24, 24, 26), (2, 2, 2)),
    ):
        a, b, c = dims
        p, q, r = costs
        budget = p + q + r
        for _ in range(4):
            t = [[rng.getrandbits(c if i < p or j < q else r) for j in range(b)] for i in range(a)]
            for axes in zip(*(random_invertible_pair(u, rng) for u in dims), strict=True):
                v = _restrict_binary(t, c, axes)
                det = binary_box(v, c, budget)
                assert det is not None and check_box(v, c, det)
                assert sum(map(len, det)) <= 2 * budget
                rbox = binary_box(v, c, budget, rng=rng, trials=512)
                assert rbox is not None and check_box(v, c, rbox)
                assert sum(map(len, rbox)) <= 2 * budget
                planted += 1

    # Headline benchmarks: side-28 dense (SR = 28) and side-60 planted h=6 (SR = 18) in 4 frames
    for d, t, b in ((28, _dense(28), 28), (60, _planted_benchmark(60, 6, 400), 18)):
        shape = (d, d, d)
        frames = [
            [units(0, d)] * 3,
            *zip(*(random_invertible_pair(d, rng) for _ in range(3)), strict=True),
            [_full_slice_frame(ops, d, rng) for ops in _pencils(t, shape)],
        ]
        for axes in frames:
            v = _restrict_binary(t, d, axes)
            det = binary_box(v, d, b)
            assert det is not None and check_box(v, d, det) and sum(map(len, det)) == b
            rbox = binary_box(v, d, b, rng=rng, trials=2048)
            assert rbox is not None and check_box(v, d, rbox) and sum(map(len, rbox)) == b
            probes = None
            if d == 60:
                assert [len(part) for part in det] == [6, 6, 6]
                assert [reduced(part) for part in det] == [reduced(part) for part in rbox]
                probes = []
                for rows, basis in zip(det, axes, strict=True):
                    assert set(reduced(rows)) == set(reduced(transpose(basis, d)[:6]))
                    probes.append(independent(units(0, d), key=lambda u: _tuple_key(rows, u)))
            assert profile_bound(rank_profiles(v, d, 10, frames=probes)) == b
    print(f"[PASS] {planted} medium planted tensors + side-28 (SR=28) and side-60 (SR=18) benchmarks in 4 frames")


def _bidegree_ideal_dim(eqs, nx, ny_vars, p, q):
    """Exact F_2-dimension of the bidegree-(p, q) part of a bilinear ideal over F_2."""
    if p < 1 or q < 1:
        return 0
    mons_x = {mon: idx for idx, mon in enumerate(combinations_with_replacement(range(nx), p))}
    mons_y = {mon: idx for idx, mon in enumerate(combinations_with_replacement(range(ny_vars), q))}
    stride = len(mons_y)
    rows = []
    for mx in combinations_with_replacement(range(nx), p - 1):
        for my in combinations_with_replacement(range(ny_vars), q - 1):
            for eq in eqs:
                row = 0
                for u, v in eq:
                    ci = mons_x[tuple(sorted(mx + (u,)))]
                    cj = mons_y[tuple(sorted(my + (v,)))]
                    row ^= 1 << (ci * stride + cj)
                rows.append(row)
    return _binary_rank(rows, 10**9)


def _slot1_equations(table):
    """Extract the first-slot bilinear forms T(e_a, -, -) as lists of (y, z) pairs."""
    return [[(j, k) for j, val in enumerate(row) for k in bits(val)] for row in table]


def _slot3_equations(table, m):
    """Extract the third-slot bilinear forms T(-, -, e_k) as lists of (x, y) pairs."""
    eqs = [[] for _ in range(m)]
    for i, row in enumerate(table):
        for j, val in enumerate(row):
            for k in bits(val):
                eqs[k].append((i, j))
    return eqs


def _homogeneous_annihilator_dim(nvars, generators, f_poly, deg):
    """Dimension of (0 :_{F_2[z]/I} f)_deg for homogeneous polynomials given as exponent-tuple lists."""
    mons_d = {m: i for i, m in enumerate(combinations_with_replacement(range(nvars), deg))}
    deg_f = len(f_poly[0])
    mons_df = {m: i for i, m in enumerate(combinations_with_replacement(range(nvars), deg + deg_f))}

    def ideal_basis(target_deg, mon_map):
        rows = []
        for g in generators:
            dg = len(g[0])
            if dg > target_deg:
                continue
            for mult in combinations_with_replacement(range(nvars), target_deg - dg):
                row = 0
                for term in g:
                    row ^= 1 << mon_map[tuple(sorted(mult + term))]
                rows.append(row)
        return reduced(rows)

    def mod_basis(mask, basis):
        for b in basis:
            if mask & (b & -b):
                mask ^= b
        return mask

    i_d = ideal_basis(deg, mons_d)
    i_df = ideal_basis(deg + deg_f, mons_df)
    pivots_d = {b & -b for b in i_d}
    coset_mons = [m for m, idx in mons_d.items() if (1 << idx) not in pivots_d]
    images = []
    for m in coset_mons:
        img = 0
        for term in f_poly:
            img ^= 1 << mons_df[tuple(sorted(m + term))]
        images.append(mod_basis(img, i_df))
    return len(coset_mons) - _binary_rank(images, 10**9)


def verify_algebraic_obstructions_and_edge_paths():
    rng = Random(4201)

    # (a) Active-quotient compression (_quotient) on rectangular tensors with max(n_i) > K(b)
    q_checked = 0
    for budget, dims, costs in (
        (2, (8, 8, 40), (1, 0, 1)),   # K(2) = 26 < 40
        (2, (8, 8, 80), (0, 1, 1)),   # K(2) = 26 < 80
        (3, (8, 8, 80), (1, 1, 1)),   # K(3) = 75 < 80
    ):
        a, b, c = dims
        p, q, r = costs
        assert max(dims) > _limit(budget)
        t = [[rng.getrandbits(c if i < p or j < q else r) for j in range(b)] for i in range(a)]
        for axes in zip(*(random_invertible_pair(u, rng) for u in dims), strict=True):
            v = _restrict_binary(t, c, axes)
            root = _Node(v, dims, [units(0, d) for d in dims], budget)
            split = _quotient(root)
            assert split is not None
            qnode, _ = split
            assert max(qnode.shape) <= _limit(budget)
            det = binary_box(v, c, budget)
            assert det is not None and check_box(v, c, det)
            assert sum(map(len, det)) <= 2 * budget
            q_checked += 1

    # (b) Large-budget (B > 12) deterministic epsilon-biased branch in full-slice frames
    # (every unit vector has contraction rank d > budget, forcing _small_bias to run)
    s_sup = list(_small_bias(20, 6, support_only=True))
    s_full = list(_small_bias(20, 6, support_only=False))
    assert set(s_sup) == set(s_full) and len(s_sup) <= 1 << 12
    for d, h, budget in ((48, 5, 15), (72, 11, 33)):
        t = [[rng.getrandbits(d if i < h or j < h else h) for j in range(d)] for i in range(d)]
        axes = [_full_slice_frame(ops, d, rng) for ops in _pencils(t, (d, d, d))]
        v = _restrict_binary(t, d, axes)
        root = _Node(v, (d, d, d), [units(0, d)] * 3, budget)
        assert root.end is None and budget > 12
        assert all(len(independent(op)) == d for p in root.pencils for op in p)
        det = binary_box(v, d, budget)
        assert det is not None and check_box(v, d, det) and sum(map(len, det)) <= 2 * budget

    # (c) Theorem 4.4: nonreduced complete intersections over F_2 (annihilator in exact degree R)
    # Example 1: (x1*y1 + x2*y2, x1*y2) in F_2[x1,x2,y1,y2], R = 2, double component P = (x1, y2)
    # f = x1 + y2 in P has NO degree-1 annihilator, but DOES have a nonzero degree-2 annihilator.
    gens1 = [[(0, 2), (1, 3)], [(0, 3)]]
    f1 = [(0,), (3,)]
    assert _homogeneous_annihilator_dim(4, gens1, f1, 1) == 0
    assert _homogeneous_annihilator_dim(4, gens1, f1, 2) >= 1
    # Example 2: (x1*y1 + x2*y2, x1*y2, x3*y3) in F_2[x1,x2,x3,y1,y2,y3], R = 3, P = (x1, y2, x3)
    gens2 = [[(0, 3), (1, 4)], [(0, 4)], [(2, 5)]]
    f2 = [(0,), (4,), (2,)]
    assert _homogeneous_annihilator_dim(6, gens2, f2, 2) == 0
    assert _homogeneous_annihilator_dim(6, gens2, f2, 3) >= 1

    # (d) Prop 4.7 Hilbert discrepancy (exact 0 for d <= j, exact 1 at d = j + 1) for j = 3..5
    # (_mixed puts the j bilinear equations of Prop 4.7 in slot 1.)
    for j in range(3, 6):
        for s in range(1, j - 1):
            eqs = _slot1_equations(_mixed(j, s))
            for deg in range(2, j + 1):
                for p in range(1, deg):
                    q = deg - p
                    assert _bidegree_ideal_dim(eqs, j, j, p, q) == _koszul_dim(j, p - 1, q - 1)
            drops = sum(
                _koszul_dim(j, p - 1, j - p) - _bidegree_ideal_dim(eqs, j, j, p, j + 1 - p)
                for p in range(1, j + 1)
            )
            assert drops == 1

    # (e) Prop 4.8 bounded-degree Hilbert obstruction (h = 1, m = 3, 4; equations in slot 3)
    for m in (3, 4):
        n = m + 1
        t1 = [[0] * n for _ in range(n)]
        t2 = [[0] * n for _ in range(n)]
        t2[0][0] = 1
        for i in range(m):
            t1[0][1 + i] ^= 1 << i
            t1[1 + i][0] ^= 1 << i
            t2[1 + i][1 + i] ^= 1 << i
        assert exact_geometric_rank(t1, m) == 2
        assert exact_geometric_rank(t2, m) == m
        if m == 3:
            assert _exact_slice_rank(t1) == 2 and _exact_slice_rank(t2) == 3
        eqs1, eqs2 = _slot3_equations(t1, m), _slot3_equations(t2, m)
        for deg in (2, 3):
            for p in range(1, deg):
                q = deg - p
                assert _bidegree_ideal_dim(eqs1, n, n, p, q) == _bidegree_ideal_dim(eqs2, n, n, p, q)
        excess = sum(
            _bidegree_ideal_dim(eqs2, n, n, p, 4 - p) - _bidegree_ideal_dim(eqs1, n, n, p, 4 - p)
            for p in range(1, 4)
        )
        assert excess == comb(m, 3)

    print(
        f"[PASS] {q_checked} _quotient compressions, B>12 epsilon-biased paths, "
        "Thm 4.4 nonreduced annihilators, Prop 4.7 (j=3..5), and Prop 4.8 (m=3,4)"
    )


def main():
    verify_small_exhaustive()
    verify_canonical_and_obstruction_tensors()
    verify_medium_and_benchmark_extraction()
    verify_algebraic_obstructions_and_edge_paths()


if __name__ == "__main__":
    main()

"""Nested full-rank restrictions and the bigraded Koszul regularity test in degree j+1.

All homogeneous calculations use ordinary polynomial rings without Boolean field
equations.
"""
from __future__ import annotations

from itertools import combinations_with_replacement, product
from math import comb

from .gf2 import bits


def _echelon(rows, field):
    pivots = {}
    for source in rows:
        row = list(source)
        for i, val in enumerate(row):
            if not val:
                continue
            if i not in pivots:
                inv = field.inv(val)
                pivots[i] = [field.mul(inv, x) for x in row]
                break
            for j, x in enumerate(pivots[i]):
                if x:
                    row[j] ^= field.mul(val, x)
    return pivots


def _multipliers(j, p):
    mons = {m: i for i, m in enumerate(combinations_with_replacement(range(j), p + 1))}
    return [
        tuple(mons[tuple(sorted(m + (a,)))] for a in range(j))
        for m in combinations_with_replacement(range(j), p)
    ]


def _codimension(j, p, q):
    """Dimension of the (p+1, q+1) ideal part for j regular bilinear forms."""
    return sum(
        (-1) ** (k + 1) * comb(j, k) * comb(j + p - k, p + 1 - k) * comb(j + q - k, q + 1 - k)
        for k in range(1, min(p + 1, q + 1, j) + 1)
    )


def _sparse_rank(rows, field, need):
    basis = {}
    for row in rows:
        while row:
            i = min(row)
            a = row[i]
            if i not in basis:
                inv = field.inv(a)
                basis[i] = {u: field.mul(inv, x) for u, x in row.items()}
                if len(basis) == need:
                    return need
                break
            for u, x in basis[i].items():
                y = row.get(u, 0) ^ field.mul(a, x)
                if y:
                    row[u] = y
                else:
                    del row[u]
    return len(basis)


def _binary_rank(rows, need):
    basis = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in basis:
                basis[i] = row
                if len(basis) == need:
                    return need
                break
            row ^= basis[i]
    return len(basis)


def _regular_step(cube, field):
    """Test regularity of the j-th bilinear slice assuming the first j-1 are regular."""
    j = len(cube)
    support = [
        [(u, v, x) for u, row in enumerate(a) for v, x in enumerate(row) if x]
        for a in cube
    ]
    binary = all(x == 1 for s in support for _, _, x in s)
    for p in range(j):
        q = j - 1 - p
        left, right = _multipliers(j, p), _multipliers(j, q)
        size = comb(j + q, q + 1)
        need = _codimension(j, p, q)
        if binary:
            it = (
                sum(1 << (a[u] * size + b[v]) for u, v, _ in f)
                for a, b, f in product(left, right, support)
            )
            rank = _binary_rank(it, need)
        else:
            it = (
                {a[u] * size + b[v]: x for u, v, x in f}
                for a, b, f in product(left, right, support)
            )
            rank = _sparse_rank(it, field, need)
        if rank < need:
            return False
    return True


def _concise(cube, field):
    a = len(cube)
    for _ in range(3):
        if len(_echelon(([x for row in u for x in row] for u in cube), field)) < a:
            return False
        cube = list(zip(*[list(zip(*u, strict=True)) for u in cube], strict=True))
    return True


def _directions(prefix, d, field):
    """Representatives modulo a fixed prefix avoiding up to 2**len(prefix) bad spaces."""
    pivots = _echelon(prefix, field)
    free = [i for i in range(d) if i not in pivots]
    for i in free:
        yield tuple(int(k == i) for k in range(d))
    if len(free) <= 1:
        return
    for z in range(1, ((len(free) - 1) << len(prefix)) + 1):
        v, x = [0] * d, 1
        for i in free:
            v[i] = x
            x = field.mul(x, z)
        yield tuple(v)


def _restrict(cube, axes, field):
    """Contract the first slot with the chosen vectors and cycle that slot to last."""
    m, n = len(cube[0]), len(cube[0][0])
    out = [[[0] * len(axes) for _ in range(n)] for _ in range(m)]
    for h, v in enumerate(axes):
        for a, c in zip(cube, v, strict=True):
            if c:
                for i, row in enumerate(a):
                    for k, x in enumerate(row):
                        if x:
                            out[i][k][h] ^= field.mul(c, x)
    return out


def _next(cube, frame, field):
    x, y, z = frame
    for a in _directions(x, len(cube), field):
        first = _restrict(cube, x + [a], field)
        for b in _directions(y, len(first), field):
            second = _restrict(first, y + [b], field)
            for c in _directions(z, len(second), field):
                small = _restrict(second, z + [c], field)
                if _concise(small, field) and _regular_step(small, field):
                    return x + [a], y + [b], z + [c]
    return None


def full_frame(ops, n, t, field):
    """Return nested full cubes through side t or None if geometric rank is below t."""
    if t <= 0:
        return [], [], []
    if min(len(ops), len(ops[0]) if ops else 0, n) < t:
        return None
    if (1 << field.degree) <= max(
        (d - j) * (1 << (j - 1))
        for d in (len(ops), len(ops[0]), n)
        for j in range(1, t + 1)
    ):
        raise ValueError("insufficient field for the moment lists")
    cube = [[[0] * n for _ in row] for row in ops]
    for a, row in zip(cube, ops, strict=True):
        for v, mask in zip(a, row, strict=True):
            for i in bits(mask):
                v[i] = 1
    frame = [], [], []
    for _ in range(t):
        frame = _next(cube, frame, field)
        if frame is None:
            return None
    return frame

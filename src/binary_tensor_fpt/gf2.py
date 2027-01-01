"""Bit-packed F_2 linear algebra and deterministic small-bias binary vector generation."""
from __future__ import annotations

from functools import cache


def bits(mask: int):
    """Yield zero-based bit indices set in mask in ascending order."""
    while mask:
        low = mask & -mask
        yield low.bit_length() - 1
        mask ^= low


def units(start: int, stop: int) -> list[int]:
    """Standard basis bit masks 2^start, ..., 2^(stop - 1)."""
    return [1 << i for i in range(start, stop)]


def ev(a: int, b: int) -> int:
    """Standard dot product <a, b> over F_2."""
    return (a & b).bit_count() & 1


def combine(values: list[int] | tuple[int, ...], mask: int) -> int:
    """XOR-sum of values[i] over all set bit indices i of mask."""
    out = 0
    for i in bits(mask):
        out ^= values[i]
    return out


class Solver:
    """Solve linear combinations of rows = target over F_2 and record the left kernel."""

    def __init__(self, rows: list[int]):
        self.basis: list[tuple[int, int, int]] = []
        self.kernel: list[int] = []
        for idx, v in enumerate(rows):
            comb = 1 << idx
            for pivot, bv, bc in self.basis:
                if v & pivot:
                    v ^= bv
                    comb ^= bc
            if v:
                self.basis.append((v & -v, v, comb))
            else:
                self.kernel.append(comb)

    def solve(self, target: int) -> int | None:
        comb = 0
        for pivot, bv, bc in self.basis:
            if target & pivot:
                target ^= bv
                comb ^= bc
        return None if target else comb


def independent(vectors, key=lambda v: v) -> list:
    """Select a maximally linearly independent subset preserving input order."""
    pivots: dict[int, int] = {}
    chosen = []
    for v in vectors:
        w = key(v)
        while w:
            i = w.bit_length()
            if i not in pivots:
                pivots[i] = w
                chosen.append(v)
                break
            w ^= pivots[i]
    return chosen


def _insert_reduced(basis: list[int], v: int) -> bool:
    for b in basis:
        if v & (b & -b):
            v ^= b
    if not v:
        return False
    pivot = v & -v
    for i, b in enumerate(basis):
        if b & pivot:
            basis[i] = b ^ v
    basis.append(v)
    return True


def reduced(vectors) -> list[int]:
    """Canonical lowest-pivot reduced basis of the F_2 span of vectors."""
    basis: list[int] = []
    for v in vectors:
        _insert_reduced(basis, v)
    return basis


def nullspace(rows, n: int) -> list[int]:
    """Basis of {x in F_2^n : <r, x> = 0 for all r in rows}."""
    basis = reduced(rows)
    pivots = 0
    for b in basis:
        pivots |= b & -b
    out = []
    for j in range(n):
        if (pivots >> j) & 1:
            continue
        x = 1 << j
        for b in basis:
            if (b >> j) & 1:
                x |= b & -b
        out.append(x)
    return out


def complement(basis, n: int, inside=None) -> list[int]:
    """Extend basis to a basis of inside (default: F_2^n)."""
    red = reduced(basis)
    pool = inside if inside is not None else units(0, n)
    return [v for v in pool if _insert_reduced(red, v)]


def dual_basis(columns: list[int], n: int) -> list[int]:
    """Return dual vectors d_j satisfying <columns[i], d_j> = [i == j]."""
    rows = list(columns)
    inv = units(0, n)
    for col in range(n):
        piv = next((r for r in range(col, n) if (rows[r] >> col) & 1), None)
        if piv is None:
            raise ValueError("columns do not form a basis of F_2^n")
        rows[col], rows[piv] = rows[piv], rows[col]
        inv[col], inv[piv] = inv[piv], inv[col]
        for r in range(n):
            if r != col and (rows[r] >> col) & 1:
                rows[r] ^= rows[col]
                inv[r] ^= inv[col]
    return [sum(1 << w for w in range(n) if (inv[w] >> j) & 1) for j in range(n)]


def transpose(columns: list[int], n: int) -> list[int]:
    """Transpose an n-row binary matrix given by column masks."""
    rows = [0] * n
    for j, v in enumerate(columns):
        for i in bits(v):
            rows[i] |= 1 << j
    return rows


def random_invertible_pair(n: int, rng) -> tuple[list[int], list[int]]:
    """Random invertible basis columns and dual basis over F_2^n."""
    cols = units(0, n)
    for _ in range(4 * n):
        i, j = rng.sample(range(n), 2)
        cols[i] ^= cols[j]
    return cols, dual_basis(cols, n)


# ---- Deterministic irreducible binary polynomials and Vandermonde-dual sampler ----


def _clmul(a: int, b: int) -> int:
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def _polymod(a: int, f: int) -> int:
    d = f.bit_length() - 1
    while a.bit_length() - 1 >= d:
        a ^= f << (a.bit_length() - 1 - d)
    return a


def _polygcd(a: int, b: int) -> int:
    while b:
        a, b = b, _polymod(a, b)
    return a


def _irreducible(f: int) -> bool:
    m = f.bit_length() - 1
    primes = [p for p in range(2, m + 1) if m % p == 0 and all(p % r for r in range(2, p))]
    x = 2

    def frob(k: int) -> int:
        y = x
        for _ in range(k):
            y = _polymod(_clmul(y, y), f)
        return y

    if frob(m) != _polymod(x, f):
        return False
    return all(_polygcd(frob(m // p) ^ x, f) == 1 for p in primes)


@cache
def field_modulus(m: int) -> int:
    """Canonical irreducible polynomial of degree m over F_2."""
    if m == 1:
        return 3
    for j in range(1, m):
        cand = (1 << m) | (1 << j) | 1
        if _irreducible(cand):
            return cand
    return next(p for p in range((1 << m) + 1, 2 << m, 2) if _irreducible(p))


def _small_bias(n: int, deg: int, *, support_only: bool = False):
    """Yield the Vandermonde-dual small-bias set on F_2^n using F_{2^deg}."""
    mod = field_modulus(deg)
    for idx_a in range(1 << deg):
        a = idx_a ^ 1
        powers = [1]
        for _ in range(1, n):
            powers.append(_polymod(_clmul(powers[-1], a), mod))
        if support_only:
            basis = independent(transpose(powers, deg))
            for mask in range(1 << len(basis)):
                yield combine(basis, mask)
            continue
        for idx_b in range(1 << deg):
            b = idx_b ^ 1
            yield sum(((p & b).bit_count() & 1) << i for i, p in enumerate(powers))

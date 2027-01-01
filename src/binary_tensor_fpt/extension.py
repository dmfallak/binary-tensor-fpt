"""Deterministic binary extension towers for nested-cube elimination.

An extension is packed in increasing polynomial powers, with the coefficient
field in the low bits.
"""
from __future__ import annotations

from functools import cache

from .gf2 import Solver, units


class Binary:
    degree = 1

    @staticmethod
    def mul(x, y):
        return x & y

    def frobenius(self, x, steps):
        for _ in range(steps):
            x = self.mul(x, x)
        return x

    def inv(self, x):
        if not x:
            raise ZeroDivisionError
        y = 1
        for _ in range(self.degree - 1):
            y = self.mul(self.mul(y, y), x)
        return self.mul(y, y)


class Quotient(Binary):
    """Quotient by X^n + sum coeff[i] X^i. Use inv only for fields."""

    def __init__(self, base, coeff):
        self.base = base
        self.width = base.degree
        self.degree = self.width * len(coeff)
        self.mask = (1 << self.width) - 1
        self.terms = [(i * self.width, c) for i, c in enumerate(coeff) if c]

    def mul(self, x, y):
        if not x or not y:
            return 0
        if x == 1 or y == 1:
            return x * y
        w, mask, mul = self.width, self.mask, self.base.mul
        out = 0
        for i in range(0, x.bit_length(), w):
            a = (x >> i) & mask
            if a:
                for j in range(0, y.bit_length(), w):
                    b = (y >> j) & mask
                    if b:
                        out ^= mul(a, b) << (i + j)
        while out.bit_length() > self.degree:
            s = (out.bit_length() - 1) // w * w
            c = out >> s
            out ^= c << s
            for i, a in self.terms:
                out ^= mul(c, a) << (s - self.degree + i)
        return out


def _component(ring):
    """Isolate one factor of a product of fields via binary idempotents."""
    axes = units(0, ring.degree)
    kernel = Solver([ring.mul(x, x) ^ x for x in axes]).kernel
    e = 1
    for f in kernel:
        e = ring.mul(e, f) or e
    return e


def _minimal(ring, x, e, limit):
    """Minimal polynomial of x on the component with identity e."""
    powers = [e]
    for _ in range(limit):
        powers.append(ring.mul(x, powers[-1]))
    relation = Solver(powers).kernel[0]
    return [(relation >> i) & 1 for i in range(relation.bit_length() - 1)]


def _prime_power(prime, n):
    """An irreducible binary polynomial of odd prime power degree n."""
    binary = Binary()
    cyclo = Quotient(binary, [1] * (prime - 1))
    seed = Quotient(binary, _minimal(cyclo, 2, _component(cyclo), prime - 1))
    a = 2
    for _ in range(seed.degree):
        roots = Quotient(seed, [a] + [0] * (prime - 1))
        e = _component(roots)
        if e == 1:
            break
        images = [roots.mul(e, x) for x in units(0, seed.degree)]
        a = Solver(images).solve(roots.mul(e, 1 << seed.degree))
        assert a is not None
    else:
        raise ArithmeticError("root order exceeds the seed field")
    field = Quotient(seed, [a] + [0] * (n - 1))
    fixed = Solver([field.frobenius(x, n) ^ x for x in units(0, field.degree)]).kernel
    x = next(v for v in fixed if field.frobenius(v, n // prime) != v)
    return _minimal(field, x, 1, n)


def extend(base, n):
    """Adjoin degree n over a field of binary degree a power of two."""
    if n < 1 or base.degree & (base.degree - 1):
        raise ValueError("expected a positive degree and a binary tower of quadratic extensions")
    while n % 2 == 0:
        axes = units(0, base.degree)
        span = Solver([base.mul(v, v) ^ v for v in axes])
        a = next(v for v in axes if span.solve(v) is None)
        base = Quotient(base, [a, 1])
        n //= 2
    for p in range(3, n + 1, 2):
        if n % p == 0:
            power = 1
            while n % p == 0:
                power *= p
                n //= p
            base = Quotient(base, _prime_power(p, power))
    return base


@cache
def working_field(size):
    """A deterministic binary field with strictly more than size elements."""
    degree = 1
    while 1 << degree <= size:
        degree *= 2
    return extend(Binary(), degree)

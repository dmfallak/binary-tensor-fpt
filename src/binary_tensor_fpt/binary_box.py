"""Deterministic and randomized FPT vanishing-box extraction for binary 3-tensors.

A table entry is a bit mask of coefficients in the third slot. A Box is a
triple of lists of independent binary equations in the original coordinates.
"""
from __future__ import annotations

from dataclasses import dataclass
from itertools import chain, pairwise, zip_longest
from random import SystemRandom

from .gf2 import (
    Solver,
    _small_bias,
    combine,
    complement,
    independent,
    nullspace,
    transpose,
    units,
)

Box = tuple[list[int], list[int], list[int]]


def _shape(table, last, width):
    m = (len(table[0]) if table else 0) if width is None else width
    if min(m, last) < 0 or any(
        len(row) != m or any(v < 0 or v.bit_length() > last for v in row)
        for row in table
    ):
        raise ValueError("expected a rectangular binary trilinear table")
    return len(table), m, last


def _pencils(table, shape):
    """Matrix entries in the two remaining slots, in increasing slot order."""
    c = shape[2]
    if not min(shape):
        return tuple(
            [[0] * shape[j] for _ in range(shape[i])]
            for i, j in ((0, 1), (1, 0), (2, 0))
        )
    return (
        table,
        list(zip(*table, strict=True)),
        list(zip(*(transpose(row, c) for row in table), strict=True)),
    )


def _matrix(pencil, v):
    return [combine(col, v) for col in zip(*pencil, strict=True)]


def _restrict(table, last, planes):
    x, y, z = planes
    projection = transpose(z, last)
    out = []
    for a in x:
        op = _matrix(table, a)
        out.append([combine(projection, combine(op, b)) for b in y])
    return out


def check_box(table, last: int, box: Box, *, width=None) -> bool:
    """Verify the equations, independence, and every surviving coefficient."""
    shape = _shape(table, last, width)
    if len(box) != 3:
        return False
    planes = []
    for rows, d in zip(box, shape, strict=True):
        if any(r < 0 or r.bit_length() > d for r in rows):
            return False
        basis = nullspace(rows, d)
        if len(rows) + len(basis) != d:
            return False
        planes.append(basis)
    return not any(map(any, _restrict(table, last, planes)))


def rank_profiles(
    table, last: int, dimension: int, *, width=None, frames=None
) -> tuple[list[int], ...]:
    """Sorted contraction ranks including zero, on at most m supplied directions per slot."""
    if dimension < 0:
        raise ValueError("negative sampling dimension")
    shape = _shape(table, last, width)
    if frames is None:
        frames = [units(0, d) for d in shape]
    ranks = []
    for pencil, frame in zip(_pencils(table, shape), frames, strict=True):
        if any(x < 0 or x.bit_length() > len(pencil) for x in frame):
            raise ValueError("probe outside its slot")
        matrices = [_matrix(pencil, v) for v in frame[:dimension]]
        n = len(matrices)
        running = [0] * len(matrices[0]) if n else []
        values = [0]
        for i in range(1, 1 << n):
            new = matrices[(i & -i).bit_length() - 1]
            running = [v ^ w for v, w in zip(running, new, strict=True)]
            values.append(len(independent(running)))
        ranks.append(sorted(values))
    return tuple(ranks)


def profile_bound(profiles) -> int:
    """Lower bound on binary slice rank from three ordered contraction-rank lists."""
    if len(profiles) != 3:
        raise ValueError("three rank profiles required")
    bounds = []
    for ranks in profiles:
        size = len(ranks)
        if not size or size & (size - 1) or ranks[0] or any(x > y for x, y in pairwise(ranks)):
            raise ValueError("expected ordered binary rank lists starting at zero")
        bounds.append(
            min(max(3 * a, a + ranks[(size >> a) - 1]) for a in range(size.bit_length()))
        )
    return min(bounds)


def _radical(pencil, last):
    return Solver(
        [sum(v << (j * last) for j, v in enumerate(row)) for row in pencil]
    ).kernel


def _complete(table, shape, bases):
    """Enlarge each retained space to the full annihilator of the other two."""
    for i, pencil in enumerate(_pencils(table, shape)):
        j, k = (t for t in range(3) if t != i)
        both = (units(0, shape[i]), bases[j], bases[k])
        matrices = _restrict(pencil, shape[k], both)
        bases[i] = _radical(matrices, len(bases[k]))
    return tuple(nullspace(basis, d) for basis, d in zip(bases, shape, strict=True))


@dataclass
class _Node:
    table: list
    shape: tuple[int, ...]
    bases: list[list[int]]
    left: int

    def __post_init__(self):
        self.pencils = _pencils(self.table, self.shape)
        limit = 2 * self.left
        self.end = None
        for i, pencil in enumerate(self.pencils):
            survivor = _radical(pencil, self.shape[1 if i == 2 else 2])
            cost = self.shape[i] - len(survivor)
            if cost <= limit and (self.end is None or cost < self.end[0]):
                self.end = cost, i, survivor
            if not cost:
                break

    def step(self, rng):
        # Two fair bits give each orientation probability at least 1/4 (1/2, 1/4, 1/4).
        i = rng.getrandbits(2) % 3
        return self.restrict(i, rng.getrandbits(self.shape[i]))

    def restrict(self, i, x):
        j, k = (t for t in range(3) if t != i)
        op = _matrix(self.pencils[i], x)
        r = len(independent(op))
        if not 0 < r <= self.left:
            return None
        keep = [units(0, d) for d in self.shape]
        keep[j] = Solver(op).kernel
        keep[k] = nullspace(op, self.shape[k])
        new = [
            [combine(old, u) for u in space]
            for old, space in zip(self.bases, keep, strict=True)
        ]
        return _Node(
            _restrict(self.table, self.shape[2], keep),
            tuple(map(len, keep)),
            new,
            self.left - r,
        )

    def finish(self):
        _, i, space = self.end
        out = self.bases.copy()
        out[i] = [combine(out[i], x) for x in space]
        return out


def _directions(d, level, *, support_only=False):
    """Every affine subspace has probability at most its density plus 2^(-level-6)."""
    degree = d.bit_length() + level + 6
    if d <= 2 * degree:
        return range(1 << d)
    return _small_bias(d, degree, support_only=support_only)


def _combinations(pencil, frame):
    """Nonzero combinations of an independent frame, in reflected binary order."""
    images = [_matrix(pencil, x) for x in frame]
    op = [0] * len(pencil[0])
    x = 0
    for j in range(1, 1 << len(frame)):
        i = (j & -j).bit_length() - 1
        x ^= frame[i]
        op = [a ^ b for a, b in zip(op, images[i], strict=True)]
        yield x, op


def _rank_frame(pencil, last, a):
    """Build a binary plane of dimension a+1 whose nonzero vectors all have rank >= 1."""
    axes = independent(
        units(0, len(pencil)),
        key=lambda x: sum(
            w << (last * i) for i, w in enumerate(pencil[x.bit_length() - 1])
        ),
    )
    if len(axes) <= a:
        return None
    return axes[: a + 1]


def _retain(pencil, b):
    """Keep a space containing every price-b witness plane in this slot."""
    kept, rest = [], []
    for i, op in enumerate(pencil):
        if len(independent(op)) <= b:
            kept.append(1 << i)
            continue
        rest.append(1 << i)
        if len(rest) > b:
            for x, candidate in _combinations(pencil, rest):
                if len(independent(candidate)) <= b:
                    kept.append(x)
                    rest.remove(x & -x)
                    break
            else:
                return None
    if rest:
        threshold = b * (b + 1)
        if all(len(independent(pencil[x.bit_length() - 1])) <= threshold for x in rest):
            kept.extend(rest)
        else:
            kept.extend(
                independent(
                    x
                    for x, op in _combinations(pencil, rest)
                    if len(independent(op)) <= threshold
                )
            )
    return kept


def _limit(b):
    return b + 2 * b * b * (b + 1)


def _quotient(root):
    """Remove compulsory equations then quotient the three flattening radicals once."""
    b = root.left
    keep = [_retain(pencil, b) for pencil in root.pencils]
    if None in keep:
        return None
    paid = sum(root.shape[i] - len(part) for i, part in enumerate(keep))
    if paid > b:
        return None
    shape = tuple(map(len, keep))
    table = _restrict(root.table, root.shape[2], keep)
    pencils = _pencils(table, shape)
    free, active = [], []
    for i, pencil in enumerate(pencils):
        radical = _radical(pencil, shape[1 if i == 2 else 2])
        if shape[i] - len(radical) > _limit(b):
            return None
        free.append([combine(keep[i], x) for x in radical])
        active.append([combine(keep[i], x) for x in complement(radical, shape[i])])
    tensor = _restrict(root.table, root.shape[2], active)
    return _Node(tensor, tuple(map(len, active)), active, b - paid), free


def _probes(pencils, b, a):
    """Interleave orientations so a long list cannot delay the others."""
    m = (b - 1) // 32
    streams = [
        chain(units(0, len(p)), _directions(len(p), a + m, support_only=True))
        for p in pencils
    ]
    for group in zip_longest(*streams):
        for i, x in enumerate(group):
            if x and m < len(independent(_matrix(pencils[i], x))) <= b:
                yield i, x


def _branches(node):
    """Each genuine branch pays at least ceil(b / 32) from the remaining budget."""
    b = node.left
    if not b:
        return
    a = b // 3
    if b > 32:
        for i, x in _probes(node.pencils, b, a):
            yield node.restrict(i, x)
        yield _Node(node.table, node.shape, node.bases, b - 1)
        return
    choices = []
    for i, pencil in enumerate(node.pencils):
        frame = _rank_frame(pencil, node.shape[1 if i == 2 else 2], a)
        if frame is None:
            raise ArithmeticError("an affordable flattening should have terminated the search")
        for x, op in _combinations(pencil, frame):
            rank = len(independent(op))
            if rank <= b:
                choices.append((-rank, i, x))
    for _, i, x in sorted(choices):
        yield node.restrict(i, x)


def _deterministic(root):
    stack = [iter((root,))]
    while stack:
        node = next(stack[-1], None)
        if node is None:
            stack.pop()
        elif node.end is not None:
            return node
        else:
            stack.append(_branches(node))
    return None


def _search(root, rng, trials):
    if root.end is not None:
        return root.finish()
    if rng is None and trials is None:
        free = [[], [], []]
        if max(root.shape) > _limit(root.left):
            split = _quotient(root)
            if split is None:
                return None
            root, free = split
        hit = _deterministic(root)
        if hit is None:
            return None
        return [a + u for a, u in zip(free, hit.finish(), strict=True)]
    if rng is None:
        rng = SystemRandom()
    if trials is None:
        trials = 32 << (9 * root.left)
    for _ in range(trials):
        node = root
        while node is not None and node.end is None:
            node = node.step(rng)
        if node is not None:
            return node.finish()
    return None


def binary_box(
    table, last: int, budget: int, *, width=None, rng=None, trials=None
) -> Box | None:
    """Return a verified vanishing box of total codimension <= 2*budget, or None on a miss.

    Default mode is deterministic in 2^{O(budget)} N^{O(1)} bit operations and succeeds
    whenever SR_{F_2}(T) <= budget. Supplying `rng` or `trials` selects the randomized
    kernel-restriction companion (per-trial success probability >= 2^{-9*budget}).
    """
    if budget < 0 or (trials is not None and trials < 0):
        raise ValueError("nonnegative budget and trial count required")
    shape = _shape(table, last, width)
    if not any(map(any, table)):
        return [], [], []
    if not budget:
        return None
    root = _Node(table, shape, [units(0, d) for d in shape], budget)
    planes = _search(root, rng, trials)
    if planes is None:
        return None
    result = _complete(table, shape, planes)
    if sum(map(len, result)) > 2 * budget or not check_box(table, last, result, width=width):
        raise ArithmeticError("invalid binary box")
    return result

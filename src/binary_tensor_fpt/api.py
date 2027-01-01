"""Pure nested-cube exact geometric rank entry points over F_2."""
from __future__ import annotations

from .binary_box import _shape
from .cubes import full_frame
from .extension import working_field


def nested_cube_witness(table, last: int, threshold: int, *, width: int | None = None):
    """Return `(frame, field)` certifying `GR(T) >= threshold`, or `None` if `GR(T) < threshold`."""
    e, f, last = _shape(table, last, width)
    if threshold <= 0:
        return ([], [], []), working_field(1)
    if min(e, f, last) < threshold:
        return None
    bound = max(
        1,
        max((d - j) << (j - 1) for d in (e, f, last) for j in range(1, threshold + 1)),
    )
    field = working_field(bound)
    frame = full_frame(table, last, threshold, field)
    if frame is None:
        return None
    return frame, field


def exact_geometric_at_least(
    table, last: int, threshold: int, *, width: int | None = None
) -> bool:
    """Decide `GR(T) >= threshold` in deterministic 2^{O(threshold)} N^{O(1)} bit operations."""
    e, f, last = _shape(table, last, width)
    if threshold <= 0:
        return True
    if min(e, f, last) < threshold:
        return False
    if threshold == 1:
        return any(any(row) for row in table)
    return nested_cube_witness(table, last, threshold, width=f) is not None


def exact_geometric_rank(
    table, last: int, *, width: int | None = None, cap: int | None = None
) -> int:
    """Compute exact geometric rank `GR(T)` (or `min(GR(T), cap)`) in 2^{O(g)} N^{O(1)} time."""
    if cap is not None and cap < 0:
        raise ValueError("negative geometric rank cap")
    e, f, last = _shape(table, last, width)
    upper = min(e, f, last) if cap is None else min(e, f, last, cap)
    g = 0
    while g < upper and exact_geometric_at_least(table, last, g + 1, width=f):
        g += 1
    return g

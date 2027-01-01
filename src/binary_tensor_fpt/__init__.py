"""Deterministic FPT algorithms for slice rank and exact geometric rank of binary 3-tensors.

Pure Python standard-library implementation (zero third-party runtime dependencies):
- Main Theorem 1: deterministic 2^{O(b)} N^{O(1)} constructive 2-approximation /
  vanishing-box extraction (`binary_box`, `check_box`, `rank_profiles`, `profile_bound`).
- Main Theorem 2: deterministic 2^{O(g)} N^{O(1)} exact geometric rank over F_2 via
  nested full cubes (`exact_geometric_at_least`, `exact_geometric_rank`,
  `nested_cube_witness`, `full_frame`, `working_field`).
"""
from __future__ import annotations

from .api import exact_geometric_at_least, exact_geometric_rank, nested_cube_witness
from .binary_box import Box, binary_box, check_box, profile_bound, rank_profiles
from .cubes import full_frame
from .extension import Binary, Quotient, extend, working_field

__all__ = [
    "Binary",
    "Box",
    "Quotient",
    "binary_box",
    "check_box",
    "exact_geometric_at_least",
    "exact_geometric_rank",
    "extend",
    "full_frame",
    "nested_cube_witness",
    "profile_bound",
    "rank_profiles",
    "working_field",
]

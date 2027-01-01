import BinaryTensorFPT.ShiftRoutes
import Mathlib.FieldTheory.Finite.GaloisField

/-! # Concrete finite-field direction source for deterministic binary extraction -/

namespace BinaryTensorFPT.ShiftRoutes

open Module BinaryBox

noncomputable section
open scoped Classical

variable {E F G : Type} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G]

def degree (d b a : ℕ) := d.log2 + 1 + (a + ridge b + 6)

abbrev FieldAt (D : Plane E) (b a : ℕ) :=
  GaloisField 2 (degree (finrank F2 D) b a)

def vectors (D : Plane E) (b a : ℕ) : FieldAt D b a × Dual F2 (FieldAt D b a) → E :=
  sample (finBasis F2 D).equivFun.symm

def directions (m : ℕ) : Picks E F G :=
  fun D _ _ b => Set.range (vectors D b (b / m))

theorem size (D : Plane E) (b a : ℕ) :
    Nat.card (Set.range (vectors D b a)) ≤ 2 ^ (2 * degree (finrank F2 D) b a) := by
  let _ : Finite (Dual F2 (FieldAt D b a)) := Module.finite_of_finite F2
  apply le_trans (Nat.card_le_card_of_surjective (Set.rangeFactorization (vectors D b a))
    Set.rangeFactorization_surjective)
  have pos : degree (finrank F2 D) b a ≠ 0 := by unfold degree; omega
  rw [Nat.card_prod, Module.natCard_eq_pow_finrank (K := F2) (V := Dual F2 (FieldAt D b a)),
    Subspace.dual_finrank_eq, GaloisField.card _ _ pos, GaloisField.finrank _ pos,
    show Nat.card F2 = 2 from by rw [Nat.card_eq_fintype_card]; exact ZMod.card 2,
    ← pow_add, two_mul]

theorem bias [Fintype E] (D : Plane E) (b a : ℕ)
    [Fintype (FieldAt D b a)] [Fintype (Dual F2 (FieldAt D b a))] :
    Bias D (vectors D b a) (1 / 2 ^ (a + ridge b + 6)) := by
  apply curve_bias
  have pos : degree (finrank F2 D) b a ≠ 0 := by unfold degree; omega
  rw [← Nat.card_eq_fintype_card, FieldAt, GaloisField.card _ _ pos]
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, degree,
    pow_add _ ((finrank F2 D).log2 + 1) (a + ridge b + 6)]
  gcongr
  exact_mod_cast (show finrank F2 D - 1 ≤ 2 ^ ((finrank F2 D).log2 + 1) from
    (Nat.sub_le _ _).trans Nat.lt_log2_self.le)

omit [FiniteDimensional F2 E] [FiniteDimensional F2 G] in
private theorem zero_on {T : Form E F G} {X : Plane E} {P : Plane F} {Q : Plane G}
    (h : ∀ x ∈ X, rk (T x) P Q = 0) : Van T X P Q := by
  intro x hx y hy z hz
  have e : rad (T x) P Q = P := by
    have u := h x hx
    unfold rk matRank at u
    exact Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
  exact (mem_rad.mp (show y ∈ rad (T x) P Q by rwa [e])).2 z hz

/-- The concrete finite field and its binary dual form a valid direction source
for any `m ≥ 2`, including at budget `b ≤ 32`. -/
theorem source (T : Form E F G) (m : ℕ) (enough : 2 ≤ m) : Source T (directions m) m := by
  intro D P Q b pos
  let a := b / m
  have small : 2 * a ≤ b := (Nat.mul_le_mul_right a enough).trans (Nat.mul_div_le b m)
  let _ : Finite E := Module.finite_of_finite F2
  let _ : Finite F := Module.finite_of_finite F2
  let _ : Fintype E := Fintype.ofFinite _
  let _ : Fintype F := Fintype.ofFinite _
  let _ : Fintype (FieldAt D b a) := Fintype.ofFinite _
  let _ : Finite (Dual F2 (FieldAt D b a)) := Module.finite_of_finite F2
  let _ : Fintype (Dual F2 (FieldAt D b a)) := Fintype.ofFinite _
  have h := bias D b a
  have inside : ∀ i, vectors D b a i ∈ D := sample_mem _
  by_cases big : 32 < b
  · exact from_bias big small h inside (fun i => Or.inl ⟨i, rfl⟩)
  by_cases early : Early T D P Q b
  · exact Or.inl early
  refine Or.inr (Or.inr ?_)
  intro X x cost
  have someRank : ∃ w ∈ X, 2 * ridge b < rk (T w) P Q := by
    by_contra! zero
    have v : Van T X P Q := zero_on fun w hw => by
      have := zero w hw
      unfold ridge at this
      omega
    exact early ⟨X, x, v, by change price D X ≤ a at cost; omega⟩
  obtain ⟨w, hw, rank⟩ := someRank
  obtain ⟨i, u, le⟩ := translated_hit x cost hw rank h inside
  exact ⟨_, ⟨i, rfl⟩, u, le⟩

theorem binary {T : Form E F G} {D : Plane E} {P : Plane F} {Q : Plane G} {b : ℕ}
    (h : Feasible T D P Q b) :
    route T (directions 3) (directions 3) (directions 3) b b D P Q ∧
    Feasible T D P Q (2 * b) := by
  have path := complete (source T 3 (by decide)) (source _ _ (by decide : 2 ≤ 3))
    (source _ _ (by decide : 2 ≤ 3)) b le_rfl h
  exact ⟨path, sound path⟩

end

end BinaryTensorFPT.ShiftRoutes

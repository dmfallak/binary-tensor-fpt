import BinaryTensorFPT.KernelSearch

/-! # Finite rational averages and kernel-membership indicator means -/

namespace BinaryTensorFPT.BinaryBox

open Module
open scoped Classical

noncomputable section

section Means

variable {I J : Type} [Fintype I] [Fintype J]

def mean (f : I → ℚ) : ℚ := (∑ i, f i) / Fintype.card I

theorem mean_comm (f : I → J → ℚ) :
    mean (fun i => mean (f i)) = mean (fun j => mean (fun i => f i j)) := by
  unfold mean
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm, mul_right_comm]

theorem mean_mono {f g : I → ℚ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

variable [Nonempty I]

theorem mean_const (c : ℚ) : mean (fun _ : I => c) = c := by
  have pos : (0 : ℚ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  rw [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ pos.ne']

theorem mean_add_const (f : I → ℚ) (c : ℚ) :
    mean (fun i => f i + c) = mean f + c := by
  have pos : (0 : ℚ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  unfold mean
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ pos.ne']

end Means

variable {E F G : Type} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G]

def test (A : Mat F G) (P : Plane F) (Q : Plane G) (y : P) : ℚ :=
  if (y : F) ∈ rad A P Q then 1 else 0

omit [FiniteDimensional F2 G] in
theorem mean_test [Fintype F] (A : Mat F G) (P : Plane F) (Q : Plane G) :
    mean (test A P Q) = 1 / 2 ^ rk A P Q := by
  let R := rad A P Q
  have inc : R ≤ P := inf_le_left
  have e : {y : P // (y : F) ∈ R} ≃ R :=
    ⟨fun y => ⟨y.val, y.property⟩, fun y => ⟨⟨y.val, inc y.property⟩, y.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have h : Fintype.card P = 2 ^ rk A P Q * Fintype.card R := card_factor inc
  have pos : (0 : ℚ) < Fintype.card R := by exact_mod_cast Fintype.card_pos
  unfold mean
  change (∑ y : P, if (y : F) ∈ R then (1 : ℚ) else 0) / Fintype.card P = _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype (fun y : P => (y : F) ∈ R), Fintype.card_congr e, h,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

omit [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
theorem rank_origin (T : Form E F G) (P : Plane F) (Q : Plane G) : rk (T 0) P Q = 0 := by
  have e : rad (T 0) P Q = P := by
    ext
    simp [mem_rad]
  rw [rk, matRank, e, Nat.sub_self]

abbrev More (F G : Type) [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G] :=
  ℕ → Plane F → Plane G → Prop

end

end BinaryTensorFPT.BinaryBox

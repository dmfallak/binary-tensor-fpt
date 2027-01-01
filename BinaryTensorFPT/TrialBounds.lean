import BinaryTensorFPT.KernelSearch
import Mathlib.Algebra.Order.Ring.Pow

/-! # Independent repetitions of randomized binary kernel restriction -/

namespace BinaryTensorFPT.TrialBounds

open BinaryBox

noncomputable section
open scoped Classical

variable {E F G : Type} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G]
  [Fintype E]

theorem average_le {T : Form E F G} {D : Plane E} {P : Plane F} {Q : Plane G} {b : ℕ}
    {next : Next F G} (h : ∀ i U V, next i U V ≤ 1) : average T D P Q b next ≤ 1 := by
  rw [average, div_le_iff₀ (by positivity), one_mul]
  apply le_trans (Finset.sum_le_card_nsmul _ _ 1 _)
  · simp
  intro a _
  unfold outcome
  dsimp
  split
  · apply h
  norm_num

variable [Fintype F] [Fintype G]

theorem ordinary_le (T : Form E F G) (t b : ℕ) (D : Plane E) (P : Plane F) (Q : Plane G) :
    chance T t b D P Q ≤ 1 := by
  induction t generalizing b D P Q with
  | zero => rw [chance]; split <;> norm_num
  | succ t ih =>
    rw [chance]
    split
    · exact le_rfl
    have p := average_le (T := T) (D := D) (P := P) (Q := Q) (b := b)
      (next := fun i U V => chance T t i D U V) (fun i U V => ih i D U V)
    have q := average_le (T := T.flip) (D := P) (P := D) (Q := Q) (b := b)
      (next := fun i U V => chance T t i U P V) (fun i U V => ih i U P V)
    have r := average_le (T := third T) (D := Q) (P := D) (Q := P) (b := b)
      (next := fun i U V => chance T t i U V Q) (fun i U V => ih i U V Q)
    linarith

/-- If success has probability at least `1 / N` then `s` independent blocks
of `N` trials miss with probability at most `2 ^ (-s)`. -/
theorem amplify {N : ℕ} {p : ℚ} (lo : 0 ≤ p) (hi : p ≤ 1)
    (bound : 1 ≤ (N : ℚ) * p) (s : ℕ) : (1 - p) ^ (s * N) ≤ (1 / 2 : ℚ) ^ s := by
  have lower : 2 ≤ (1 + p) ^ N := (show 2 ≤ 1 + (N : ℚ) * p by linarith).trans
    (one_add_mul_le_pow (by linarith) N)
  have nonneg : 0 ≤ 1 - p := by linarith
  have cap : (1 - p) ^ N * (1 + p) ^ N ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (by positivity) (by nlinarith)
  rw [Nat.mul_comm, pow_mul]
  apply pow_le_pow_left₀ (by positivity)
  linarith [mul_le_mul_of_nonneg_left lower (pow_nonneg nonneg N)]

variable [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G]

theorem ordinary_miss {T : Form E F G} {D : Plane E} {P : Plane F} {Q : Plane G} {b : ℕ}
    (ok : Feasible T D P Q b) (s : ℕ) :
    (1 - chance T b b D P Q) ^ (s * 2 ^ (9 * b)) ≤ (1 / 2 : ℚ) ^ s := by
  apply amplify (nonneg _ _ _ _ _ _) (ordinary_le _ _ _ _ _ _)
  push_cast
  exact BinaryBox.success _ le_rfl ok

end

end BinaryTensorFPT.TrialBounds

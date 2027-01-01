import BinaryTensorFPT.Means
import BinaryTensorFPT.Cubes

/-! # Small-bias binary samplers from Vandermonde curves and dual functionals -/

namespace BinaryTensorFPT.BinaryBox

open Module
open scoped Classical

noncomputable section

variable {E I : Type} [AddCommGroup E] [Module F2 E]

def sign (a : F2) : ℚ := bitSign a

omit [Module F2 E] in
theorem cancel_sign [Fintype E] {f : E → F2} (x : E) (h : ∀ y, f (y + x) = f y + 1) :
    mean (fun y => sign (f y)) = 0 := by
  have e : (∑ y, sign (f (y + x))) = ∑ y, sign (f y) :=
    Equiv.sum_comp (Equiv.addRight x) (fun y => sign (f y))
  have swap (y) : sign (f (y + x)) = -sign (f y) := by
    simp only [sign, h, bitSign_add, bitSign_one, mul_neg_one, Int.cast_neg]
  simp_rw [swap, Finset.sum_neg_distrib] at e
  rw [mean, show (∑ y, sign (f y)) = 0 by linarith, zero_div]

omit [Module F2 E] in
theorem mean_of_zero [Fintype E] (f : E → F2) (z : ∀ x, f x = 0) :
    mean (fun x => sign (f x)) = 1 := by
  simp only [z, sign, bitSign_zero, Int.cast_one, mean_const]

section Bias

variable [Fintype I] [Fintype E]

def Bias (D : Plane E) (samples : I → E) (ε : ℚ) : Prop :=
  ∀ (f : E → F2), (∀ x y, f (x + y) = f x + f y) → ∀ w ∈ D,
    mean (fun i => sign (f (w + samples i))) ≤ mean (fun x : D => sign (f x)) + ε

theorem uniform_bias (D : Plane E) {ε : ℚ} (hε : 0 ≤ ε) : Bias D D.subtype ε := by
  intro f _ w hw
  have eq : (∑ i : D, sign (f (w + D.subtype i))) = ∑ x : D, sign (f x) :=
    Equiv.sum_comp (Equiv.addLeft (⟨w, hw⟩ : D)) (fun x => sign (f x))
  rw [mean, eq, ← mean]
  exact le_add_of_nonneg_right hε

end Bias

section Curve

variable {K : Type} [Field K] [Algebra F2 K] {n : ℕ} {D : Plane E}

/-- For each character the exceptional power vectors form a linear space
over the sampling field, even though the character is only binary. -/
def exceptional (s : (Fin n → F2) ≃ₗ[F2] D) (f : E → F2)
    (add : ∀ x y, f (x + y) = f x + f y) : Submodule K (Fin n → K) where
  carrier := {v | ∀ l : Dual F2 K, f (s (fun i => l (v i))) = 0}
  zero_mem' := by
    intro l
    have h := add 0 0
    rw [add_zero, vec_add_self] at h
    have e : (fun i : Fin n => l ((0 : Fin n → K) i)) = 0 := by ext; simp
    rw [e, map_zero, Submodule.coe_zero, h]
  add_mem' := by
    intro v w hv hw l
    change ∀ l : Dual F2 K, f (s (fun i => l (v i))) = 0 at hv
    change ∀ l : Dual F2 K, f (s (fun i => l (w i))) = 0 at hw
    change f (s (fun i => l (v i + w i))) = 0
    have e : (fun i => l (v i + w i)) = (fun i => l (v i)) + (fun i => l (w i)) := by
      ext
      simp
    rw [e, map_add, Submodule.coe_add, add, hv, hw, add_zero]
  smul_mem' := by
    intro c v hv l
    exact hv (l.comp ((LinearMap.mulLeft K c).restrictScalars F2))

theorem exceptional_ne_top (s : (Fin n → F2) ≃ₗ[F2] D) (f : E → F2)
    (add : ∀ x y, f (x + y) = f x + f y) (x : D) (ne : f x ≠ 0) :
    exceptional (K := K) s f add ≠ ⊤ := by
  obtain ⟨l, unit⟩ := Projective.exists_dual_eq_one F2 (one_ne_zero : (1 : K) ≠ 0)
  let v : Fin n → K := fun i => if s.symm x i = 0 then 0 else 1
  have eq : (fun i => l (v i)) = s.symm x := by
    funext i
    rcases f2_eq_zero_or_one (s.symm x i) with a | a <;> simp [v, a, unit]
  intro top
  have hv : v ∈ exceptional s f add := top.symm ▸ Submodule.mem_top
  have e : f (s (fun i => l (v i))) = 0 := hv l
  rw [eq, LinearEquiv.apply_symm_apply] at e
  exact ne e

def sample (s : (Fin n → F2) ≃ₗ[F2] D) (a : K × Dual F2 K) : E :=
  s (fun i => a.2 (Cubes.curve n a.1 i))

theorem sample_mem (s : (Fin n → F2) ≃ₗ[F2] D) (a : K × Dual F2 K) : sample s a ∈ D :=
  (s _).property

theorem mean_pair {A B : Type} [Fintype A] [Fintype B] (f : A × B → ℚ) :
    mean f = mean (fun a => mean (fun b => f (a, b))) := by
  simp only [mean, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv,
    ← Finset.sum_mul, mul_inv_rev, mul_assoc]

variable [Fintype K] [Fintype (Dual F2 K)]

omit [Fintype K] in
theorem curve_cancel (s : (Fin n → F2) ≃ₗ[F2] D) (f : E → F2)
    (add : ∀ x y, f (x + y) = f x + f y) (w : E) (a : K)
    (h : Cubes.curve n a ∉ exceptional s f add) :
    mean (fun l : Dual F2 K => sign (f (w + sample s (a, l)))) = 0 := by
  change ¬∀ l : Dual F2 K, f (s (fun i => l (Cubes.curve n a i))) = 0 at h
  push Not at h
  obtain ⟨m, ne⟩ := h
  have one : f (sample s (a, m)) = 1 := (f2_eq_zero_or_one _).resolve_left ne
  refine cancel_sign (f := fun l => f (w + sample s (a, l))) m fun l => ?_
  have e : sample s (a, l + m) = sample s (a, l) + sample s (a, m) := by
    unfold sample
    rw [← Submodule.coe_add, ← map_add]
    rfl
  rw [e, ← add_assoc, add, one]

/-- Vandermonde sampling with all binary linear functionals. -/
theorem curve_bias [Fintype E] (s : (Fin n → F2) ≃ₗ[F2] D) {ε : ℚ}
    (size : ((n - 1 : ℕ) : ℚ) / Fintype.card K ≤ ε) :
    Bias D (sample (K := K) s) ε := by
  intro f add w hw
  by_cases zero : ∀ x : D, f x = 0
  · have a : ∀ i : K × Dual F2 K, f (w + sample s i) = 0 :=
      fun i => zero ⟨_, D.add_mem hw (sample_mem s i)⟩
    rw [mean_of_zero _ a, mean_of_zero _ zero]
    exact le_add_of_nonneg_right (le_trans (by positivity) size)
  push Not at zero
  obtain ⟨x, ne⟩ := zero
  have one := (f2_eq_zero_or_one _).resolve_left ne
  have z : mean (fun u : D => sign (f u)) = 0 :=
    cancel_sign (f := fun u : D => f u) x fun u => by rw [Submodule.coe_add, add, one]
  let U := exceptional (K := K) s f add
  rw [z, zero_add, mean_pair]
  calc
    _ ≤ mean (fun a : K => if Cubes.curve n a ∈ U then 1 else 0) := by
      apply mean_mono
      intro a
      split
      · rw [← mean_const (I := Dual F2 K) 1]
        apply mean_mono
        intro l
        rcases f2_eq_zero_or_one (f (w + sample s (a, l))) with e | e <;>
          simp [sign, e, bitSign_zero, bitSign_one]
      exact le_of_eq (curve_cancel s f add w a (by assumption))
    _ ≤ _ := by
      rw [mean, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      apply le_trans _ size
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast Cubes.hits Finset.univ U (exceptional_ne_top s f add x ne)

end Curve

end

end BinaryTensorFPT.BinaryBox

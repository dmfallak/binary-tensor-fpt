import BinaryTensorFPT.Prelude
import Mathlib.RingTheory.Derivation.Basic

/-! # Trilinear extension evaluation and tangent vanishing via derivations -/

namespace BinaryTensorFPT.Geometric

open Module

noncomputable section

variable {l m n : ℕ} {K : Type} [Field K] [Algebra F2 K]

def trilinear (T : Fin l → Fin m → Fin n → F2)
    (x : Fin l → K) (y : Fin m → K) (z : Fin n → K) : K :=
  ∑ i, ∑ j, ∑ k, algebraMap F2 K (T i j k) * x i * y j * z k

theorem differentiate (T : Fin l → Fin m → Fin n → F2)
    (x : Fin l → K) (y : Fin m → K) (z : Fin n → K) (D : Derivation F2 K K) :
    D (trilinear T x y z) =
      trilinear T (D ∘ x) y z + trilinear T x (D ∘ y) z + trilinear T x y (D ∘ z) := by
  simp only [trilinear, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, Function.comp_apply]
  ring

def directions (x : Fin l → K) : Derivation F2 K K →ₗ[K] (Fin l → K) where
  toFun D := D ∘ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Both kernel equations hold identically when the opposite vector varies. -/
theorem tangent (T : Fin l → Fin m → Fin n → F2)
    (x u : Fin l → K) (y : Fin m → K) (z : Fin n → K)
    (hy : ∀ w, trilinear T x y w = 0) (hz : ∀ v, trilinear T x v z = 0)
    (hu : u ∈ (directions x).range) : trilinear T u y z = 0 := by
  obtain ⟨D, rfl⟩ := hu
  have h := differentiate T x y z D
  rw [hy, map_zero, hz (D ∘ y), hy, add_zero, add_zero] at h
  exact h.symm

theorem tangent_dimension (x : Fin l → K)
    (determined : Function.Injective (directions x))
    [FiniteDimensional K (Derivation F2 K K)] :
    finrank K (directions x).range = finrank K (Derivation F2 K K) :=
  (LinearEquiv.ofInjective (directions x) determined).finrank_eq.symm

end

end BinaryTensorFPT.Geometric

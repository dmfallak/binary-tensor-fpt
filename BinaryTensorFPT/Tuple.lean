import BinaryTensorFPT.BoxDescent
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basis

namespace BinaryTensorFPT.Tuple

open Module Geometric KaehlerDifferential
open scoped IntermediateField.algebraAdjoinAdjoin

noncomputable section

variable {l : ℕ} {K : Type} [Field K] [Algebra F2 K]

theorem determined (x : Fin l → K) (h : IntermediateField.adjoin F2 (Set.range x) = ⊤) :
    Function.Injective (directions x) := by
  intro D E eq
  ext y
  have hy : y ∈ IntermediateField.adjoin F2 (Set.range x) := h.symm ▸ IntermediateField.mem_top
  refine IntermediateField.adjoin_induction F2 (motive := fun z _ => D z = E z)
    ?_ ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i,rfl⟩
    exact congrFun eq i
  · intro a
    simp
  · intro a b _ _ u v
    rw [map_add,map_add,u,v]
  · intro a _ u
    rw [Derivation.leibniz_inv,Derivation.leibniz_inv,u]
  · intro a b _ _ u v
    rw [Derivation.leibniz,Derivation.leibniz,u,v]

theorem transfer_basis {A B : Type} [CommRing A] [CommRing B] [Algebra F2 A]
    [Algebra F2 B] [Algebra B K] [IsScalarTower F2 B K] [Algebra.FormallyEtale B K]
    (e : A ≃ₐ[F2] B) {ι : Type} [Finite ι] (b : Basis ι A Ω[A⁄F2]) :
    Nonempty (Basis ι K (Derivation F2 K K)) := by
  classical
  let : Algebra A B := e.toAlgHom.toAlgebra
  let : Algebra A K := ((algebraMap B K).comp (algebraMap A B)).toAlgebra
  let : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F2 A K := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply A B K]
    change algebraMap F2 K r = algebraMap B K (e (algebraMap F2 A r))
    rw [e.commutes,← IsScalarTower.algebraMap_apply]
  let : Algebra.FormallyEtale A B :=
    .of_equiv (AlgEquiv.ofBijective (Algebra.ofId A B) e.bijective)
  let : Algebra.FormallyEtale A K := .comp A B K
  let c := (b.baseChange K).map (tensorKaehlerEquivOfFormallyEtale F2 A K)
  exact ⟨c.dualBasis.map (linearMapEquivDerivation F2 K)⟩

theorem separating {ι : Type} [Finite ι] {v : ι → K} (hv : AlgebraicIndependent F2 v)
    [Algebra.IsSeparable (IntermediateField.adjoin F2 (Set.range v)) K] :
    Nonempty (Basis ι K (Derivation F2 K K)) := by
  let B := Algebra.adjoin F2 (Set.range v)
  let L := IntermediateField.adjoin F2 (Set.range v)
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  have : Algebra.FormallyEtale B L := .of_isLocalization (nonZeroDivisors B)
  have : Algebra.FormallyEtale B K := .comp B L K
  exact transfer_basis hv.aevalEquiv (mvPolynomialBasis F2 ι)

theorem dimension (x : Fin l → K) (h : IntermediateField.adjoin F2 (Set.range x) = ⊤) :
    finrank K (directions x).range = (Algebra.trdeg F2 K).toNat := by
  have : Algebra.EssFiniteType F2 K := by
    rw [← IntermediateField.fg_top_iff, ← h]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range _)
  obtain ⟨s,hs,sep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField F2 K
  have : Algebra.IsSeparable (IntermediateField.adjoin F2 (Set.range ((↑) : s → K))) K := by
    convert! sep <;> simp
  obtain ⟨b⟩ := separating hs.1
  have := Module.Finite.of_basis b
  rw [tangent_dimension x (determined x h),finrank_eq_card_basis b,← hs.cardinalMk_eq_trdeg]
  simp

open Descent BoxDescent

variable {m n : ℕ}

def contraction (T : Tables l m n) (x : Fin l → K) := finrank K (form T x).range

def score (T : Tables l m n) (x : Fin l → K) :=
  l - (Algebra.trdeg F2 K).toNat + contraction T x

def Attains (T : Tables l m n) (a : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra F2 L) (x : Fin l → L),
    IntermediateField.adjoin F2 (Set.range x) = ⊤ ∧ score T x = a

def rank (T : Tables l m n) := sInf {a | Attains T a}

omit [Algebra F2 K] in
theorem range_cost (M : (Fin m → K) →ₗ[K] Dual K (Fin n → K)) :
    cost M.ker = finrank K M.range ∧ cost M.range.dualCoannihilator = finrank K M.range := by
  have h := M.finrank_range_add_finrank_ker
  have e := Subspace.finrank_add_finrank_dualCoannihilator_eq M.range
  rw [finrank_fin_fun] at h e
  have u := complement M.ker
  have v := complement M.range.dualCoannihilator
  omega

theorem tangent_box (T : Tables l m n) (x : Fin l → K) :
    Box T (directions x).range (form T x).ker (form T x).range.dualCoannihilator := by
  intro u hu y hy z hz
  apply tangent T x u y z _ _ hu
  · intro w
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hy) w
  · intro v
    exact (Submodule.mem_dualCoannihilator z).mp hz _ ⟨v,rfl⟩

theorem from_tuple (T : Tables l m n) (x : Fin l → K)
    (h : IntermediateField.adjoin F2 (Set.range x) = ⊤) :
    ∃ (U : Space F2 l) (V : Space F2 m) (W : Space F2 n),
      Box T U V W ∧ 2*(cost U + cost V + cost W) ≤
        3*(l - (Algebra.trdeg F2 K).toNat + 2*contraction T x) := by
  obtain ⟨U,V,W,v,b⟩ := binary_box (tangent_box T x)
  refine ⟨U,V,W,v,?_⟩
  have c := complement (directions x).range
  rw [dimension x h] at c
  rw [(range_cost _).1,(range_cost _).2] at b
  change 2*(cost U + cost V + cost W) ≤
    3*(cost (directions x).range + contraction T x + contraction T x) at b
  omega

theorem upper {T : Tables l m n} {a : ℕ} (ha : Attains T a) :
    ∃ (U : Space F2 l) (V : Space F2 m) (W : Space F2 n),
      Box T U V W ∧ cost U + cost V + cost W ≤ 3*a := by
  obtain ⟨L,_,_,x,h,rfl⟩ := ha
  obtain ⟨U,V,W,v,b⟩ := from_tuple T x h
  refine ⟨U,V,W,v,?_⟩
  unfold score
  omega

end
end BinaryTensorFPT.Tuple

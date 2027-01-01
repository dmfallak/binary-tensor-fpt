import BinaryTensorFPT.Generic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Trace.Basic

namespace BinaryTensorFPT.Cubes

open Module

noncomputable section

variable {K : Type} [Field K] {n d j : ℕ}

def curve (n : ℕ) (x : K) : Fin n → K := fun i => x ^ i.val

theorem full_span (v : Fin n → K) (hv : Function.Injective v) :
    Submodule.span K (Set.range (curve n ∘ v)) = ⊤ := by
  have li : LinearIndependent K (curve n ∘ v) :=
    Matrix.linearIndependent_rows_of_det_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card li,Module.finrank_pi]

theorem hits (s : Finset K) (U : Submodule K (Fin n → K)) (h : U ≠ ⊤)
    [DecidablePred fun x => curve n x ∈ U] :
    (s.filter fun x => curve n x ∈ U).card ≤ n-1 := by
  let a := s.filter fun x => curve n x ∈ U
  by_contra! big
  have size : Fintype.card (Fin n) ≤ Fintype.card a := by
    rw [Fintype.card_fin,Fintype.card_coe]
    change n-1 < a.card at big
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le size
  let v : Fin n → K := fun i => (f i).val
  have hi : Function.Injective v := Subtype.val_injective.comp f.injective
  apply h
  apply top_unique
  rw [← full_span v hi]
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact (Finset.mem_filter.mp (f i).property).2

theorem avoid {ι : Type} [Fintype ι] (s : Finset K) (U : ι → Submodule K (Fin n → K))
    (h : ∀ i, U i ≠ ⊤) (budget : Fintype.card ι * (n-1) < s.card) :
    ∃ x ∈ s, ∀ i, curve n x ∉ U i := by
  classical
  let a (i : ι) := s.filter fun x => curve n x ∈ U i
  by_contra! cover
  have sub : s ⊆ Finset.univ.biUnion a := by
    intro x hx
    obtain ⟨i,hi⟩ := cover x hx
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,hi⟩⟩
  have bound : (Finset.univ.biUnion a).card ≤ Fintype.card ι * (n-1) :=
    Finset.card_biUnion_le.trans (calc
      ∑ i, (a i).card ≤ ∑ _ : ι, (n-1) := Finset.sum_le_sum fun i _ => hits s (U i) (h i)
      _ = _ := by simp)
  exact budget.not_ge ((Finset.card_le_card sub).trans bound)

def Except (K : Type) [Field K] (n m : ℕ) (P : (Fin n → K) → Prop) :=
  ∃ U : Fin m → Submodule K (Fin n → K), (∀ i, U i ≠ ⊤) ∧
    ∀ v, (∀ i, v ∉ U i) → P v

theorem choose {m : ℕ} {P : (Fin n → K) → Prop} (s : Finset K) (h : Except K n m P)
    (size : m*(n-1) < s.card) : ∃ x ∈ s, P (curve n x) := by
  obtain ⟨U,hU,out⟩ := h
  obtain ⟨x,hx,good⟩ := avoid s U hU (by simpa using size)
  exact ⟨x,hx,out _ good⟩

theorem three {p q : ℕ} (s : Finset K)
    {P : (Fin n → K) → (Fin p → K) → (Fin q → K) → Prop}
    (h : Except K n (2^j) fun u => Except K p (2^j) fun v => Except K q (2^j) (P u v))
    (a : 2^j*(n-1) < s.card) (b : 2^j*(p-1) < s.card) (c : 2^j*(q-1) < s.card) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, P (curve n x) (curve p y) (curve q z) := by
  obtain ⟨x,hx,u⟩ := choose s h a
  obtain ⟨y,hy,v⟩ := choose s u b
  exact ⟨x,hx,y,hy,choose s v c⟩

section Pairing

variable {R A L : Type} [CommRing R] [CommRing A] [Algebra R A]
  [Field L] [Algebra K L] [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem trace_witness (π : A →+* L) (clear : ∀ z : L, ∃ a : A, ∃ b : K, b ≠ 0 ∧ π a = b • z) :
    ∃ a, Algebra.trace K L (π a) ≠ 0 := by
  by_contra! zero
  apply Algebra.trace_ne_zero K L
  ext z
  obtain ⟨a,b,ne,e⟩ := clear z
  have r := zero a
  rw [e,map_smul,smul_eq_mul] at r
  exact (mul_eq_zero.mp r).resolve_left ne

theorem separator (f : A) (π : A →+* L) (hf : π f = 0)
    (clear : ∀ z : L, ∃ a : A, ∃ b : K, b ≠ 0 ∧ π a = b • z)
    (i : R →+* K) (hi : Function.Injective i)
    (tr : Dual R A) (lift : ∀ a, i (tr a) = Algebra.trace K L (π a))
    (e : A ≃ₗ[R] Dual R A) (μ : Dual R A) (pair : ∀ u v, e u v = μ (u*v)) :
    ∃ g : A, g ≠ 0 ∧ f*g = 0 ∧ e g = tr := by
  obtain ⟨g,hg⟩ := e.surjective tr
  refine ⟨g,?_,?_,hg⟩
  · intro h
    obtain ⟨a,ha⟩ := trace_witness π clear
    apply ha
    rw [← lift,← hg,h,map_zero,LinearMap.zero_apply,map_zero]
  · apply e.injective
    ext x
    rw [map_zero,LinearMap.zero_apply,pair,show f*g*x = g*(f*x) by ring,← pair,hg]
    apply hi
    rw [lift,map_mul,hf,zero_mul,map_zero,map_zero]

end Pairing

theorem loss {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    finrank K f.range < finrank K V ↔ ∃ g, g ≠ 0 ∧ f g = 0 := by
  have a := f.finrank_range_add_finrank_ker
  constructor
  · intro h
    by_contra! no
    have hk : f.ker = ⊥ := eq_bot_iff.mpr (by
      intro x hx
      rw [Submodule.mem_bot]
      by_contra ne
      exact no _ ne (LinearMap.mem_ker.mp hx))
    rw [hk,finrank_bot] at a
    omega
  · rintro ⟨g,ne,hg⟩
    have nn : Nontrivial f.ker := ⟨⟨⟨g,LinearMap.mem_ker.mpr hg⟩,0,
      fun h => ne (congrArg Subtype.val h)⟩⟩
    have := Module.finrank_pos (R := K) (M := f.ker)
    omega

theorem array_size {p q : ℕ} (s : p + q + 1 = j) :
    Nat.choose (j+p) (p+1) * Nat.choose (j+q) (q+1) ≤ 2^(3*j) := by
  refine (Nat.mul_le_mul (Nat.choose_le_two_pow ..) (Nat.choose_le_two_pow ..)).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem log_bound (pos : d ≠ 0) (h : j ≤ 2*(Nat.log 2 d+1)) : 2^j ≤ (2*d)^2 := by
  refine (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h).trans ?_
  rw [Nat.mul_comm, pow_mul, pow_succ 2 (Nat.log 2 d), Nat.mul_comm]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ pos)) _

end
end BinaryTensorFPT.Cubes

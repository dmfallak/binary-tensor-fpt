import BinaryTensorFPT.Descent
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace BinaryTensorFPT.BoxDescent

open Module Submodule Adapted Descent Geometric FlagLinear

noncomputable section

variable {l m n d : ℕ} {K : Type} [Field K]

abbrev Space (K : Type) [Field K] (n : ℕ) := Submodule K (Fin n → K)

def cost (X : Space K n) := finrank K ((Fin n → K) ⧸ X)

theorem complement (X : Space K n) : cost X + finrank K X = n := by
  simpa [cost,Module.finrank_pi] using X.finrank_quotient_add_finrank

theorem frame (X : Space K n) :
    ∃ (b : Axes K n) (p : Weight n), p ∈ Set.Icc 0 1 ∧
      (∀ i, b i ∈ X ∨ p i = 1) ∧ ∑ i, p i ≤ (cost X : ℝ) := by
  classical
  let s := std K n
  let P (i : Fin n) := ∃ x ∈ X, Leads s 0 x i
  have sel (i : Fin n) : ∃ x, Leads s 0 x i ∧ (P i → x ∈ X) := by
    by_cases h : P i
    · obtain ⟨x,hx,leadX⟩ := h
      exact ⟨x,leadX,fun _ => hx⟩
    · exact ⟨s i, axis s 0 i, fun u => (h u).elim⟩
  choose w hw inside using sel
  have li := triangular hw
  have top : span K (Set.range w) = ⊤ := eq_of_le_of_finrank_eq le_top
    (by rw [finrank_span_eq_card li, finrank_top, Module.finrank_pi])
  let b := Basis.mk li top.ge
  let p : Weight n := fun i => if ¬P i then 1 else 0
  refine ⟨b,p,⟨fun i => ?_, fun i => ?_⟩,?_,?_⟩
  · change 0 ≤ p i
    unfold p
    split <;> simp
  · change p i ≤ 1
    unfold p
    split <;> simp
  · intro i
    by_cases h : P i
    · left
      simpa [b] using inside i h
    · exact Or.inr (ite_eq_left h)
  · have h := pivot_bound s 0 X P (fun x hx _ a => ⟨x,hx,a⟩)
    have eq := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
    rw [Finset.card_univ,Fintype.card_fin] at eq
    have c := complement X
    unfold p
    rw [Finset.sum_boole]
    exact_mod_cast (show (Finset.univ.filter fun i => ¬P i).card ≤ cost X by omega)

variable [Algebra F2 K]

def Box (T : Tables l m n) (X : Space K l) (Y : Space K m) (Z : Space K n) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, trilinear T x y z = 0

variable {T : Tables l m n} {X : Space K l} {Y : Space K m} {Z : Space K n}

theorem from_box (h : Box T X Y Z) :
    ∃ q ∈ feasible T K, price q ≤ ((cost X + cost Y + cost Z : ℕ) : ℝ) := by
  obtain ⟨b,p,hp,u,h₁⟩ := frame X
  obtain ⟨c,q,hq,v,h₂⟩ := frame Y
  obtain ⟨e,r,hr,w,h₃⟩ := frame Z
  refine ⟨(p,q,r), ⟨(b,c,e), ⟨⟨hp.1,hq.1,hr.1⟩,⟨hp.2,hq.2,hr.2⟩⟩, ?_⟩, ?_⟩
  · intro i j k ne
    change 1 ≤ p i + q j + r k
    have hpi : 0 ≤ p i := hp.1 i
    have hqj : 0 ≤ q j := hq.1 j
    have hrk : 0 ≤ r k := hr.1 k
    rcases u i with hi | hi
    · rcases v j with hj | hj
      · rcases w k with hk | hk
        · exact (ne (h _ hi _ hj _ hk)).elim
        · linarith
      · linarith
    · linarith
  · rw [Nat.cast_add,Nat.cast_add]
    exact add_le_add (add_le_add h₁ h₂) h₃

def grid (d : ℕ) (p : Weight n) (i : Fin n) := ⌈(d:ℝ)*p i⌉₊

theorem grid_bill (d : ℕ) {p : Weight n} (hp : 0 ≤ p) :
    ((∑ i, grid d p i : ℕ) : ℝ) ≤ (d:ℝ)*(∑ i, p i) + n := by
  rw [Nat.cast_sum,Finset.mul_sum]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    (Nat.ceil_lt_add_one (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (hp i))).le)
  simpa [grid,Finset.sum_add_distrib] using h

theorem grid_mass (d a : ℕ) {p : Prices l m n} (hp : 0 ≤ p) (h : price p ≤ a) :
    mass (grid d p.1) (grid d p.2.1) (grid d p.2.2) ≤ d*a+(l+m+n) := by
  have h₁ := grid_bill d hp.1
  have h₂ := grid_bill d hp.2.1
  have h₃ := grid_bill d hp.2.2
  have h₄ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) d)
  unfold price at h₄
  unfold mass
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_add,Nat.cast_mul]
  linarith

theorem grid_cover {p : Prices l m n} {i : Fin l} {j : Fin m} {k : Fin n} (d : ℕ)
    (h : 1 ≤ p.1 i + p.2.1 j + p.2.2 k) :
    d ≤ grid d p.1 i + grid d p.2.1 j + grid d p.2.2 k := by
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_add]
  have e := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) d)
  rw [mul_one,mul_add,mul_add] at e
  exact e.trans (add_le_add (add_le_add (Nat.le_ceil _) (Nat.le_ceil _)) (Nat.le_ceil _))

def keep (b : Axes K n) (w : Fin n → ℕ) (i : ℕ) : Space K n :=
  plane b (fun j => (w j : ℝ)) (fun x => 3*x ≤ i)

omit [Algebra F2 K] in
theorem keep_cost (b : Axes K n) (w : Fin n → ℕ) (i : ℕ) :
    cost (keep b w i) = bill w i := by
  have h := complement (keep b w i)
  have e := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun j => 3*w j ≤ i)
  rw [Finset.card_univ,Fintype.card_fin] at e
  simp only [not_le] at e
  unfold keep at h ⊢
  rw [dimension] at h
  have r : (Finset.univ.filter fun j => (3:ℝ)*(w j : ℝ) ≤ i) =
      (Finset.univ.filter fun j => 3*w j ≤ i) := by
    ext j
    simp only [Finset.mem_filter]
    norm_cast
  rw [r] at h
  rw [bill,← Finset.card_filter]
  omega

omit [Algebra F2 K] in
theorem keep_small {b : Axes K n} {w : Fin n → ℕ} {i : ℕ} {x : Fin n → K}
    (h : x ∈ keep b w i) {j : Fin n} (ne : b.coord j x ≠ 0) : 3*w j ≤ i := by
  have hh : (3:ℝ)*(w j : ℝ) ≤ i := membership.mp h _ ne
  exact_mod_cast hh

theorem rounded_box {B : Bases K l m n} {p : Prices l m n} {i j k : ℕ}
    (h : Covers (support T B) p) (lt : i+j+k < 3*d) :
    Box T (keep B.1 (grid d p.1) i) (keep B.2.1 (grid d p.2.1) j)
      (keep B.2.2 (grid d p.2.2) k) := by
  intro x hx y hy z hz
  rw [expand T B]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => ?_
  by_contra ne
  obtain ⟨u, ne⟩ := mul_ne_zero_iff.mp ne
  obtain ⟨v, ne⟩ := mul_ne_zero_iff.mp ne
  obtain ⟨w, active⟩ := mul_ne_zero_iff.mp ne
  have h₁ := keep_small hx u
  have h₂ := keep_small hy v
  have h₃ := keep_small hz w
  have h₄ := grid_cover d (h.2 a b c active)
  omega

theorem integer_bound {s a c m : ℕ} (large : 3*s < d)
    (hm : m ≤ d*a+s) (hc : 2*d*c ≤ 3*m) : 2*c ≤ 3*a := by
  have h : d*(2*c) < d*(3*a+1) := calc
    d*(2*c) = 2*d*c := by ring
    _ ≤ 3*m := hc
    _ ≤ 3*(d*a+s) := by omega
    _ < 3*(d*a) + d := by omega
    _ = d*(3*a+1) := by ring
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left h)

theorem round_cover {B : Bases K l m n} {p : Prices l m n} {a : ℕ}
    (h : Covers (support T B) p) (bound : price p ≤ a) :
    ∃ (U : Space K l) (V : Space K m) (W : Space K n),
      Box T U V W ∧ 2*(cost U + cost V + cost W) ≤ 3*a := by
  let d := 3*(l+m+n)+1
  obtain ⟨i,j,k,small,hc⟩ := FlagLinear.round (show 0 < d from Nat.succ_pos _)
    (grid d p.1) (grid d p.2.1) (grid d p.2.2)
  refine ⟨_,_,_,rounded_box h small,?_⟩
  rw [keep_cost,keep_cost,keep_cost]
  exact integer_bound (Nat.lt_succ_self _) (grid_mass d a h.1.1 bound) hc

theorem binary_box (h : Box T X Y Z) :
    ∃ (U : Space F2 l) (V : Space F2 m) (W : Space F2 n),
      Box T U V W ∧ 2*(cost U + cost V + cost W) ≤ 3*(cost X + cost Y + cost Z) := by
  obtain ⟨D,B,p,-,bin,opt⟩ := common_minimum T K
  obtain ⟨q,hq,cheap⟩ := from_box h
  have hq' := (opt.2 q hq).1
  rw [Descent.uniform,Descent.uniform] at hq'
  exact round_cover bin.1 (hq'.trans cheap)

end
end BinaryTensorFPT.BoxDescent

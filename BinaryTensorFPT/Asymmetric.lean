import BinaryTensorFPT.Generic

namespace BinaryTensorFPT.Asymmetric

open Adapted BoxDescent Descent Geometric FlagLinear

noncomputable section

variable {l m n d : ℕ}

def left (u : Fin (4*d)) : Fin (4*d) :=
  if h : u.val < d then ⟨4*(d-1-u.val),by omega⟩
  else if h : u.val < 2*d then ⟨4*(2*d-1-u.val)+1,by omega⟩
  else if h : u.val < 3*d then ⟨4*(3*d-1-u.val)+2,by omega⟩
  else ⟨4*(4*d-1-u.val)+3,by omega⟩

def right (u : Fin (4*d)) : Fin (4*d) :=
  if h : u.val < d then ⟨u.val+3*d,by omega⟩
  else if h : u.val < 2*d then ⟨u.val+d,by omega⟩
  else if h : u.val < 3*d then ⟨u.val-d,by omega⟩
  else ⟨u.val-3*d,by omega⟩

theorem left_inj : Function.Injective (@left d) := by
  intro u v eq
  apply Fin.ext
  have h := congrArg Fin.val eq
  simp only [left] at h
  split_ifs at h <;> simp only at h <;> omega

theorem right_inj : Function.Injective (@right d) := by
  intro u v eq
  apply Fin.ext
  have h := congrArg Fin.val eq
  simp only [right] at h
  split_ifs at h <;> simp only at h <;> omega

theorem draw (u : Fin (4*d)) :
    3*((left u).val/2) + 3*u.val + 3*(right u).val < 3*(5*d) := by
  simp only [left,right]
  split_ifs <;> simp only <;> omega

theorem expected (w : Fin l → ℕ) (r : ℕ) :
    (∑ u : Fin (4*d), bill w (3*(u.val/(r+1)))) ≤ (r+1) * ∑ j, w j := by
  unfold bill
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  let A := Finset.univ.filter fun u : Fin (4*d) => 3*(u.val/(r+1)) < 3*w j
  have incl : A.image Fin.val ⊆ Finset.range ((r+1)*w j) := by
    intro i hi
    obtain ⟨u,h,rfl⟩ := Finset.mem_image.mp hi
    have h' := (Finset.mem_filter.mp h).2
    rw [Finset.mem_range, mul_comm (r+1) (w j), ← Nat.div_lt_iff_lt_mul (Nat.succ_pos r)]
    exact Nat.lt_of_mul_lt_mul_left h'
  have h := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h
  exact h

def charge (a : Fin l → ℕ) (b : Fin m → ℕ) (c : Fin n → ℕ) :=
  2*(∑ i, a i) + (∑ j, b j) + ∑ k, c k

theorem round (pos : 0 < d) (a : Fin l → ℕ) (b : Fin m → ℕ) (c : Fin n → ℕ) :
    ∃ i j k : ℕ, i+j+k < 3*(5*d) ∧
      4*d*(bill a i + bill b j + bill c k) ≤ charge a b c := by
  let f (u : Fin (4*d)) :=
    bill a (3*((left u).val/2)) + bill b (3*u.val) + bill c (3*(right u).val)
  let L := Equiv.ofBijective (@left d) (Finite.injective_iff_bijective.mp left_inj)
  let R := Equiv.ofBijective (@right d) (Finite.injective_iff_bijective.mp right_inj)
  have e₁ : (∑ u : Fin (4*d), bill a (3*((left u).val/2))) ≤ 2 * ∑ j, a j :=
    (Fintype.sum_equiv L _ (fun u => bill a (3*(u.val/2))) (fun _ => rfl)).le.trans (expected a 1)
  have simple {v} (w : Fin v → ℕ) : (∑ u : Fin (4*d), bill w (3*u.val)) ≤ ∑ j, w j := by
    simpa using expected (d := d) w 0
  have e₃ : (∑ u : Fin (4*d), bill c (3*(right u).val)) ≤ ∑ j, c j :=
    (Fintype.sum_equiv R _ (fun u => bill c (3*u.val)) (fun _ => rfl)).le.trans (simple c)
  have bound : ∑ u, f u ≤ charge a b c := by
    simp only [f, Finset.sum_add_distrib, charge]
    exact Nat.add_le_add (Nat.add_le_add e₁ (simple b)) e₃
  have live : (Finset.univ : Finset (Fin (4*d))).Nonempty := ⟨⟨0, by omega⟩, by simp⟩
  obtain ⟨u, _, small⟩ := Finset.exists_min_image _ f live
  refine ⟨_, _, _, draw u, ?_⟩
  simpa only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin, f] using
    (Finset.sum_le_sum (s := Finset.univ) small).trans bound

variable {K : Type} [Field K] [Algebra F2 K]
variable {T : Tables l m n} {X : Space K l} {Y : Space K m} {Z : Space K n}

theorem weighted_box (h : Box T X Y Z) :
    ∃ q ∈ feasible T K, weighted 2 q ≤ ((2*cost X + cost Y + cost Z : ℕ) : ℝ) := by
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
  · simp only [weighted,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    linarith

theorem grid_charge (d a : ℕ) {p : Prices l m n} (hp : 0 ≤ p) (h : weighted 2 p ≤ a) :
    charge (grid d p.1) (grid d p.2.1) (grid d p.2.2) ≤ d*a+(2*l+m+n) := by
  have h₁ := grid_bill d hp.1
  have h₂ := grid_bill d hp.2.1
  have h₃ := grid_bill d hp.2.2
  have h₄ := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) d)
  unfold weighted at h₄
  unfold charge
  apply Nat.cast_le (α := ℝ) |>.mp
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith

theorem binary (h : Box T X Y Z) :
    ∃ (U : Space F2 l) (V : Space F2 m) (W : Space F2 n),
      Box T U V W ∧ 4*(cost U + cost V + cost W) ≤ 5*(2*cost X + cost Y + cost Z) := by
  obtain ⟨D,B,p,-,bin,opt⟩ := common_minimum T K 2
  obtain ⟨q,hq,cheap⟩ := weighted_box h
  let d := 2*l+m+n+1
  let a := 2*cost X + cost Y + cost Z
  have hc := grid_charge (5*d) a bin.1.1.1 (((opt.2 q hq).1).trans cheap)
  obtain ⟨i,j,k,small,hb⟩ := Asymmetric.round (show 0 < d from Nat.succ_pos _)
    (grid (5*d) p.1) (grid (5*d) p.2.1) (grid (5*d) p.2.2)
  refine ⟨_,_,_,rounded_box bin.1 small,?_⟩
  rw [keep_cost,keep_cost,keep_cost]
  have bound {b : ℕ} (e : 4*d*b ≤ 5*d*a+(2*l+m+n)) : 4*b ≤ 5*a := by
    have lt : d*(4*b) < d*(5*a+1) := calc
      _ = 4*d*b := by ring
      _ ≤ 5*d*a + (2*l+m+n) := e
      _ < 5*d*a + d := Nat.add_lt_add_left (Nat.lt_succ_self _) _
      _ = d*(5*a+1) := by ring
    exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_left lt)
  exact bound (hb.trans hc)

theorem comparison (T : Tables l m n) :
    SliceRankBounds (trilinear (K := F2) T) (Tuple.rank T) (5*Tuple.rank T/2) := by
  refine ⟨(Tuple.comparison T).1,?_⟩
  obtain ⟨L,_,_,x,h,eq⟩ := Tuple.attainment T
  obtain ⟨U,V,W,v,b⟩ := binary (Tuple.tangent_box T x)
  refine ⟨U,V,W,?_,v⟩
  have c := complement (directions x).range
  rw [Tuple.dimension x h] at c
  rw [(Tuple.range_cost _).1,(Tuple.range_cost _).2] at b
  change cost U + cost V + cost W ≤ 5*Tuple.rank T/2
  change 4*(cost U + cost V + cost W) ≤
    5*(2*cost (directions x).range + Tuple.contraction T x + Tuple.contraction T x) at b
  unfold Tuple.score at eq
  omega

end
end BinaryTensorFPT.Asymmetric

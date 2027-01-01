import BinaryTensorFPT.BinarySampler

/-! # Finding a large binary contraction inside an unknown subspace -/

namespace BinaryTensorFPT.BinaryBox

open Module
open scoped Classical

noncomputable section

variable {E F G I : Type} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G]

def indicator (Z : Plane E) (x : E) : ℚ := if x ∈ Z then 1 else 0

theorem indicator_fourier (Z : Plane E) [Fintype (Dual F2 (E ⧸ Z))] (x : E) :
    indicator Z x = mean (fun l : Dual F2 (E ⧸ Z) => sign (l (Z.mkQ x))) := by
  have e : Z.mkQ x = 0 ↔ x ∈ Z := by rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  unfold indicator
  split
  · rename_i hx
    exact (mean_of_zero (fun l : Dual F2 (E ⧸ Z) => l (Z.mkQ x))
      fun l => by rw [e.mpr hx,map_zero]).symm
  rename_i hx
  obtain ⟨l,one⟩ := Projective.exists_dual_eq_one F2 (mt e.mp hx)
  exact (cancel_sign (f := fun t : Dual F2 (E ⧸ Z) => t (Z.mkQ x)) l
    fun t => by rw [LinearMap.add_apply,one]).symm

variable [Fintype E] [Fintype I] [Nonempty I]
  {D X : Plane E} {v : I → E} {ε : ℚ}

theorem bias_lower (err : 0 ≤ ε) (h : Bias D v ε) (f : E → F2)
    (add : ∀ x y, f (x+y) = f x + f y) {w : E} (hw : w ∈ D)
    (inside : ∀ i, v i ∈ D) :
    mean (fun x : D => sign (f x)) ≤ mean (fun i => sign (f (w + v i))) + ε := by
  by_cases all : ∀ x : D, f x = 0
  · have all' (i : I) : f (w + v i) = 0 := all ⟨_,D.add_mem hw (inside i)⟩
    rw [mean_of_zero _ all]
    simp only [all',sign,bitSign_zero,Int.cast_one,mean_const]
    exact le_add_of_nonneg_right err
  push Not at all
  obtain ⟨x,ne⟩ := all
  have one := (f2_eq_zero_or_one _).resolve_left ne
  have z : mean (fun y : D => sign (f y)) = 0 :=
    cancel_sign (f := fun y : D => f y) x fun y => by rw [Submodule.coe_add,add,one]
  have neg (i : I) : sign (f (w+x.val+v i)) = -sign (f (w+v i)) := by
    rw [add_right_comm,add,one]
    simp [sign,bitSign_add,bitSign_one]
  have a := h f add (w+x.val) (D.add_mem hw x.property)
  simp_rw [neg] at a
  rw [z,mean,Finset.sum_neg_distrib,neg_div,← mean] at a
  rw [z]
  linarith

variable [FiniteDimensional F2 E]

theorem sample_indicator (err : 0 ≤ ε) (h : Bias D v ε) (inside : ∀ i, v i ∈ D)
    (Z : Plane E) {w : E} (hw : w ∈ D) :
    mean (fun i => indicator Z (w+v i)) ≤ mean (fun x : D => indicator Z x) + ε ∧
    mean (fun x : D => indicator Z x) ≤ mean (fun i => indicator Z (w+v i)) + ε := by
  let _ : Finite (Dual F2 (E ⧸ Z)) := Module.finite_of_finite F2
  let _ : Fintype (Dual F2 (E ⧸ Z)) := Fintype.ofFinite _
  simp_rw [indicator_fourier Z]
  rw [mean_comm,mean_comm (fun (x : D) (l : Dual F2 (E ⧸ Z)) => sign (l (Z.mkQ x)))]
  constructor
  · rw [← mean_add_const]
    exact mean_mono fun l => h (fun x => l (Z.mkQ x)) (by intros; simp) _ hw
  rw [← mean_add_const]
  exact mean_mono fun l => bias_lower err h (fun x => l (Z.mkQ x)) (by intros; simp) hw inside

omit [Fintype I] [Nonempty I] in
theorem indicator_mass (sub : X ≤ D) :
    mean (fun x : D => indicator X x) = 1 / 2^price D X := by
  let e : {y : D // (y : E) ∈ X} ≃ X :=
    ⟨fun y => ⟨y.val, y.property⟩, fun y => ⟨⟨y.val, sub y.property⟩, y.property⟩,
      fun _ => rfl, fun _ => rfl⟩
  have pos : (0 : ℚ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  unfold mean indicator
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    ← Fintype.card_subtype (fun y : D => (y : E) ∈ X), Fintype.card_congr e, card_factor sub,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

variable [FiniteDimensional F2 F] [Fintype F] {T : Form E F G} {P : Plane F} {Q : Plane G}

def weightOn (T : Form E F G) (X : Plane E) (P : Plane F) (Q : Plane G) (x : E) : ℚ :=
  indicator X x / 2 ^ rk (T x) P Q

def tests (T : Form E F G) (X : Plane E) {P : Plane F} (Q : Plane G) (y : P) : Plane E :=
  X ⊓ (Q.subtype.dualMap.comp (T.flip y)).ker

omit [Fintype E] [FiniteDimensional F2 E] [FiniteDimensional F2 F] [Fintype F] in
theorem mem_tests {y : P} {x : E} : x ∈ tests T X Q y ↔ x ∈ X ∧ y.val ∈ rad (T x) P Q := by
  rw [tests,Submodule.mem_inf,LinearMap.mem_ker,mem_rad]
  refine and_congr_right fun _ => ⟨fun e => ⟨y.property,?_⟩,fun e => ?_⟩
  · intro z hz
    exact DFunLike.congr_fun e (⟨z,hz⟩ : Q)
  ext z
  exact e.2 z z.property

omit [Fintype E] [FiniteDimensional F2 E] in
theorem weightOn_mean (T : Form E F G) (X : Plane E) (P : Plane F) (Q : Plane G) (x : E) :
    weightOn T X P Q x = mean (fun y : P => indicator (tests T X Q y) x) := by
  unfold weightOn
  by_cases hx : x ∈ X
  · simp only [indicator,hx,mem_tests,true_and,↓reduceIte]
    exact (mean_test (T x) P Q).symm
  simp only [indicator,hx,mem_tests,false_and,↓reduceIte,zero_div,mean_const]

theorem shifted (err : 0 ≤ ε) (h : Bias D v ε) (inside : ∀ i, v i ∈ D)
    (T : Form E F G) (X : Plane E) (P : Plane F) (Q : Plane G) {w : E} (hw : w ∈ D) :
    mean (fun i => weightOn T X P Q (v i)) ≤
      mean (fun i => weightOn T X P Q (w+v i)) + 2*ε := by
  simp_rw [weightOn_mean]
  rw [mean_comm, mean_comm (fun i (y : P) => indicator (tests T X Q y) (w + v i)),
    ← mean_add_const]
  apply mean_mono
  intro y
  have a := (sample_indicator err h inside (tests T X Q y) D.zero_mem).1
  simp only [zero_add] at a
  have c := (sample_indicator err h inside (tests T X Q y) hw).2
  linarith

omit [Nonempty I] in
theorem mean_divisor (f : I → ℚ) (r : ℚ) :
    mean (fun i => f i / r) = mean f / r := by
  simp only [mean,div_eq_mul_inv,← Finset.sum_mul]
  ring

private theorem gap {a m : ℕ} {p : ℚ}
    (density : 1 / 2^a ≤ p + (1:ℚ)/2^(a+m+6))
    (both : p / 2^m ≤ p / 2^(m+1) + 2 * ((1:ℚ)/2^(a+m+6))) : False := by
  rw [pow_add,pow_add] at density
  rw [pow_succ,pow_add,pow_add] at both
  field_simp at density both
  have one : (1:ℚ) ≤ 2^m := one_le_pow₀ (by norm_num)
  linarith [mul_le_mul_of_nonneg_right both (show (0:ℚ) ≤ 2^m by positivity)]

/-- If a contraction of rank greater than 2m exists in a space of
price a, epsilon-biased directions hit rank greater than m in that
space. The proof compares translates of binary kernel densities. -/
theorem translated_hit {w : E} {m a : ℕ} (sub : X ≤ D) (cost : price D X ≤ a)
    (hw : w ∈ X) (large : 2*m < rk (T w) P Q)
    (h : Bias D v (1/2^(a+m+6))) (inside : ∀ i, v i ∈ D) :
    ∃ i, v i ∈ X ∧ m < rk (T (v i)) P Q := by
  by_contra! low
  have den := (sample_indicator (by positivity) h inside X D.zero_mem).2
  simp only [zero_add,indicator_mass sub] at den
  let f := fun i => indicator X (v i)
  apply gap (a := a) (m := m) (p := mean f)
  · exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) cost)).trans den
  have l : mean f / 2^m ≤ mean (fun i => weightOn T X P Q (v i)) := by
    rw [← mean_divisor]
    apply mean_mono
    intro i
    by_cases t : v i ∈ X
    · simp only [f,weightOn,indicator,t,↓reduceIte]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (low i t))
    simp [f,weightOn,indicator,t]
  have u : mean (fun i => weightOn T X P Q (w + v i)) ≤ mean f / 2^(m+1) := by
    rw [← mean_divisor]
    apply mean_mono
    intro i
    have same : w + v i ∈ X ↔ v i ∈ X := X.add_mem_iff_right hw
    by_cases t : v i ∈ X
    · simp only [f,weightOn,indicator,same,t,↓reduceIte]
      have pair := rank_pair (T w) (T (v i)) P Q
      rw [add_comm w,map_add]
      have := low i t
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    simp [f,weightOn,indicator,same,t]
  exact l.trans ((shifted (by positivity) h inside T X P Q (sub hw)).trans (add_le_add_left u _))

def ridge (b : ℕ) := (b-1)/12

variable [FiniteDimensional F2 G]

omit [Fintype F] [FiniteDimensional F2 E] in
/-- Above the preceding budget, every first subspace of price at most
a third of the budget contains a contraction large enough for translation. -/
theorem large_on {b : ℕ} (pos : 0 < b) (live : ¬Feasible T D P Q (b-1))
    (sub : X ≤ D) (small : 3*price D X ≤ b) :
    ∃ w ∈ X, 2 * ridge b < rk (T w) P Q := by
  by_contra! low
  obtain ⟨Y,y,Z,z,van,le⟩ := rectangle (T.comp X.subtype) P Q
  have cap : total (T.comp X.subtype) P Q ≤ Fintype.card X * (2*ridge b) := by
    calc
      _ ≤ ∑ _x : X, 2*ridge b := Finset.sum_le_sum (fun x _ => low x x.property)
      _ = _ := by simp
  have bound : price P Y + price Q Z ≤ 4*(2*ridge b) := by
    apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := X))
    rw [Nat.mul_left_comm]
    exact le.trans (Nat.mul_le_mul_left 4 cap)
  exact live ⟨X,sub,Y,y,Z,z,fun x hx => van ⟨x,hx⟩,by unfold ridge at bound; omega⟩

theorem useful {a b : ℕ} (pos : 0 < b) (live : ¬Feasible T D P Q (b-1))
    (h : Bias D v (1/2^(a+ridge b+6))) (inside : ∀ i, v i ∈ D)
    (sub : X ≤ D) (cost : price D X ≤ a) (small : 3*a ≤ b) :
    ∃ i, v i ∈ X ∧ ridge b < rk (T (v i)) P Q := by
  obtain ⟨w,hw,big⟩ := large_on pos live sub (by omega)
  exact translated_hit sub cost hw big h inside

end

end BinaryTensorFPT.BinaryBox

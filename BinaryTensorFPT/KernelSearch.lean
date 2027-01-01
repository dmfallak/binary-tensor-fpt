import BinaryTensorFPT.BinaryBox

/-! # Probability of a successful binary restriction path -/

namespace BinaryTensorFPT.BinaryBox

open Module
open scoped Classical

noncomputable section

variable {E F G : Type} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G]

def Van (T : Form E F G) (X : Plane E) (Y : Plane F) (Z : Plane G) :=
  VanishingBox (fun x y z => T x y z) X Y Z

/-- Move the third argument to the front. -/
def third (T : Form E F G) : Form G E F :=
  LinearMap.flip {
    toFun := fun x => (T x).flip
    map_add' := by intros; ext; simp
    map_smul' := by intros; ext; simp }

variable [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G]

def Feasible (T : Form E F G) (D : Plane E) (P : Plane F) (Q : Plane G) (k : ℕ) : Prop :=
  ∃ X ≤ D, ∃ Y ≤ P, ∃ Z ≤ Q, Van T X Y Z ∧ price D X + price P Y + price Q Z ≤ k

variable {T : Form E F G} {D X : Plane E} {P Y : Plane F} {Q Z : Plane G} {k b : ℕ}

omit [FiniteDimensional F2 E] in
theorem residual (x : X ≤ D) (y : Y ≤ P) (z : Z ≤ Q) (van : Van T X Y Z)
    (cost : price D X + price P Y + price Q Z ≤ b) (a : E) (ha : a ∈ X) :
    rk (T a) P Q ≤ b ∧ Feasible T D (rad (T a) P Q) (rad (T a).flip Q P) (b - rk (T a) P Q) := by
  have := step_drop y z (A := T a) (van a ha)
  exact ⟨by omega, X, x, _, inf_le_right, _, inf_le_right,
    fun u hu v hv w hw => van _ hu _ hv.1 _ hw.1, by omega⟩

omit [FiniteDimensional F2 E] in
/-- Lifting an arbitrary successful child has the claimed cost, independently
of the witness used to prove a lower bound on the success probability. -/
theorem lift (a : E) (r : rk (T a) P Q ≤ b)
    (h : Feasible T D (rad (T a) P Q) (rad (T a).flip Q P) (2*(b-rk (T a) P Q))) :
    Feasible T D P Q (2*b) := by
  obtain ⟨X,x,Y,y,Z,z,van,cost⟩ := h
  have p : rad (T a) P Q ≤ P := inf_le_left
  have q : rad (T a).flip Q P ≤ Q := inf_le_left
  refine ⟨X, x, Y, y.trans p, Z, z.trans q, van, ?_⟩
  have := step_cost (T a) P Q
  rw [← price_add y p, ← price_add z q]
  omega

omit [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
theorem swap : Feasible T.flip P D Q k ↔ Feasible T D P Q k := by
  constructor <;> rintro ⟨U,u,V,v,W,w,f,c⟩ <;>
    exact ⟨V,v,U,u,W,w,fun i hi j hj l hl => f j hj i hi l hl, by omega⟩

omit [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
theorem cycle : Feasible (third T) Q D P k ↔ Feasible T D P Q k := by
  constructor
  · rintro ⟨U,u,V,v,W,w,f,c⟩
    exact ⟨V,v,W,w,U,u,fun i hi j hj l hl => f l hl i hi j hj, by omega⟩
  rintro ⟨U,u,V,v,W,w,f,c⟩
  exact ⟨W,w,U,u,V,v,fun i hi j hj l hl => f j hj l hl i hi, by omega⟩

theorem free (h : Feasible T D P Q 0) : Van T D P Q := by
  obtain ⟨X,x,Y,y,Z,z,van,cost⟩ := h
  unfold price at cost
  rw [← Submodule.eq_of_le_of_finrank_le x (by omega),
    ← Submodule.eq_of_le_of_finrank_le y (by omega), ← Submodule.eq_of_le_of_finrank_le z (by omega)]
  exact van

abbrev Next (F G : Type) [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G] :=
  ℕ → Plane F → Plane G → ℚ

def outcome (T : Form E F G) (P : Plane F) (Q : Plane G) (b : ℕ) (next : Next F G) (a : E) : ℚ :=
  let r := rk (T a) P Q
  if 0 < r ∧ r ≤ b then next (b-r) (rad (T a) P Q) (rad (T a).flip Q P) else 0

variable [Fintype E]

def average (T : Form E F G) (D : Plane E) (P : Plane F) (Q : Plane G)
    (b : ℕ) (next : Next F G) : ℚ :=
  (∑ a : D, outcome T P Q b next a) / Fintype.card D

def factor (k : ℕ) : ℚ := 2 ^ (9*k)

variable {next : Next F G}

omit [Fintype E] [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
theorem outcome_nonneg (pos : ∀ i U V, 0 ≤ next i U V) (a : E) :
    0 ≤ outcome T P Q b next a := by
  unfold outcome
  dsimp
  split
  · apply pos
  exact le_rfl

omit [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
theorem average_nonneg (pos : ∀ i U V, 0 ≤ next i U V) : 0 ≤ average T D P Q b next :=
  div_nonneg (Finset.sum_nonneg fun _ _ => outcome_nonneg pos _) (by positivity)

private theorem pay {a r b : ℕ} {v : ℚ} (pos : 0 < r) (le : r ≤ b) (h : a ≤ 4*r)
    (ih : 1 ≤ factor (b-r) * v) : 28 * 2^a ≤ factor b * v := by
  have e : factor b = (2:ℚ)^(9*r) * factor (b-r) := by
    unfold factor
    rw [← pow_add, show 9*r+9*(b-r) = 9*b by omega]
  rw [e, mul_assoc]
  calc
    _ ≤ (2:ℚ)^5 * 2^a := by gcongr; norm_num
    _ ≤ (2:ℚ)^(9*r) := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := le_mul_of_one_le_right (by positivity) ih

/-- One orientation, with a least-cost first space and a minimum rectangle
on it, contributes enough probability for the entire induction. -/
theorem orientation (x : X ≤ D) (y : Y ≤ P) (z : Z ≤ Q) (van : Van T X Y Z)
    (cost : price D X + price P Y + price Q Z ≤ b)
    (cheap : 2 * price D X ≤ price P Y + price Q Z)
    (active : 0 < price P Y + price Q Z)
    (least : ∀ U ≤ P, ∀ V ≤ Q, Van T X U V → price P Y + price Q Z ≤ price P U + price Q V)
    (pos : ∀ i U V, 0 ≤ next i U V)
    (ih : ∀ i < b, ∀ U V, Feasible T D U V i → 1 ≤ factor i * next i U V) :
    4 ≤ factor b * average T D P Q b next := by
  let d := price P Y + price Q Z
  let S := Finset.univ.filter fun a : X => d ≤ 8 * rk (T a) P Q
  have upper (a : X) : rk (T a) P Q ≤ d := by
    have h := step_drop y z (A := T a) (van _ a.property)
    unfold d
    omega
  have count : Fintype.card X ≤ 7 * S.card :=
    many (T.comp X.subtype) P Q active upper fun U u V v h =>
      least _ u _ v fun a ha => h ⟨a,ha⟩
  let inc : X ↪ D := ⟨Submodule.inclusion x, Submodule.inclusion_injective x⟩
  let f (a : D) := factor b * outcome T P Q b next a
  have lower (a : X) (ha : a ∈ S) : 28 * (2:ℚ)^price D X ≤ f (inc a) := by
    have large : d ≤ 8 * rk (T a) P Q := (Finset.mem_filter.mp ha).2
    unfold d at large
    have good : 0 < rk (T a) P Q := by omega
    obtain ⟨le, valid⟩ := residual x y z van cost a a.property
    change _ ≤ factor b * outcome T P Q b next a
    unfold outcome
    dsimp
    rw [ite_eq_left ⟨good, le⟩]
    exact pay good le (by omega) (ih _ (by omega) _ _ valid)
  have sum : (S.card : ℚ) * (28 * 2^price D X) ≤ ∑ a : D, f a := by
    calc
      _ = ∑ _a ∈ S, (28:ℚ) * 2^price D X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ S, f (inc a) := Finset.sum_le_sum lower
      _ = ∑ a ∈ S.map inc, f a := (Finset.sum_map S inc f).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
        mul_nonneg (by unfold factor; positivity) (outcome_nonneg pos _)
  rw [average, ← mul_div_assoc, le_div_iff₀ (by positivity), Finset.mul_sum]
  refine le_trans ?_ sum
  rw [card_factor x]
  push_cast
  have h : (Fintype.card X : ℚ) ≤ 7 * S.card := by exact_mod_cast count
  calc
    _ ≤ 4 * (2 ^ price D X * (7 * (S.card:ℚ))) := by gcongr
    _ = _ := by ring

variable [Fintype F] [Fintype G]

/-- Success probability for the path without early completion by a flattening.
Each trial uses two fair bits for the orientation and a uniform binary
direction in that slot. The first orientation occurs twice. -/
def chance (T : Form E F G) : ℕ → ℕ → Plane E → Plane F → Plane G → ℚ
  | 0, _, D, P, Q => if Van T D P Q then 1 else 0
  | t+1, b, D, P, Q =>
    if Van T D P Q then 1 else
    (2 * average T D P Q b (fun i U V => chance T t i D U V) +
      average T.flip P D Q b (fun i U V => chance T t i U P V) +
      average (third T) Q D P b (fun i U V => chance T t i U V Q)) / 4

omit [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
theorem nonneg (T : Form E F G) (t b : ℕ) (D : Plane E) (P : Plane F) (Q : Plane G) :
    0 ≤ chance T t b D P Q := by
  induction t generalizing b D P Q with
  | zero => rw [chance]; split <;> norm_num
  | succ t ih =>
    rw [chance]
    split
    · norm_num
    refine div_nonneg (add_nonneg (add_nonneg (mul_nonneg (by norm_num) ?_) ?_) ?_) (by norm_num)
    all_goals exact average_nonneg fun _ _ _ => ih _ _ _ _

private theorem one_le (b : ℕ) : 1 ≤ factor b * 1 := by
  rw [mul_one]
  exact one_le_pow₀ (by norm_num)

private theorem combine_chances {u v w : ℚ} (a : 0 ≤ u) (c : 0 ≤ v) (d : 0 ≤ w)
    (h : 4 ≤ factor b * u ∨ 4 ≤ factor b * v ∨ 4 ≤ factor b * w) :
    1 ≤ factor b * ((2*u+v+w)/4) := by
  have hp : 0 ≤ factor b := by unfold factor; positivity
  have := mul_nonneg hp a
  have := mul_nonneg hp c
  have := mul_nonneg hp d
  rcases h with h|h|h <;> linarith

/-- On every promised tensor the success probability is at least 2^(-9b).
The witness and the least-cost orientation are used only in the proof. -/
theorem success (t : ℕ) (ht : b ≤ t) (h : Feasible T D P Q b) :
    1 ≤ factor b * chance T t b D P Q := by
  induction t generalizing b D P Q with
  | zero =>
    have e : b = 0 := by omega
    subst b
    rw [chance, ite_eq_left (free h)]
    exact one_le _
  | succ t ih =>
    rw [chance]
    split
    · exact one_le _
    rename_i live
    apply combine_chances
    · exact average_nonneg fun _ _ _ => nonneg _ _ _ _ _ _
    · exact average_nonneg fun _ _ _ => nonneg _ _ _ _ _ _
    · exact average_nonneg fun _ _ _ => nonneg _ _ _ _ _ _
    let k := Nat.find (show ∃ i, Feasible T D P Q i from ⟨b,h⟩)
    have bound : k ≤ b := Nat.find_min' _ h
    have best (i) (hi : Feasible T D P Q i) : k ≤ i := Nat.find_min' _ hi
    have pos : 0 < k := Nat.pos_of_ne_zero fun e => live (free (e ▸
      (show Feasible T D P Q k from Nat.find_spec _)))
    obtain ⟨X,x,Y,y,Z,z,v,cost⟩ : Feasible T D P Q k := Nat.find_spec _
    have optimal := best _ ⟨X,x,Y,y,Z,z,v,le_rfl⟩
    by_cases a : 2 * price D X ≤ price P Y + price Q Z
    · left
      apply orientation x y z v (cost.trans bound) a (by omega)
      · intro U u V w van
        have := best _ ⟨X,x,U,u,V,w,van,le_rfl⟩
        omega
      · exact fun _ _ _ => nonneg _ _ _ _ _ _
      exact fun i hi _ _ valid => ih (by omega) valid
    right
    by_cases c : 2 * price P Y ≤ price D X + price Q Z
    · left
      have flip : Van T.flip Y X Z := fun j hj i hi l hl => v i hi j hj l hl
      apply orientation y x z flip (by omega) c (by omega)
      · intro U u V w van
        have := best _ (swap.mp ⟨Y,y,U,u,V,w,van,le_rfl⟩)
        omega
      · exact fun _ _ _ => nonneg _ _ _ _ _ _
      exact fun i hi _ _ valid => ih (by omega) (swap.mp valid)
    right
    have last : Van (third T) Z X Y := fun l hl i hi j hj => v i hi j hj l hl
    apply orientation z x y last (by omega) (by omega) (by omega)
    · intro U u V w van
      have := best _ (cycle.mp ⟨Z,z,U,u,V,w,van,le_rfl⟩)
      omega
    · exact fun _ _ _ => nonneg _ _ _ _ _ _
    exact fun i hi _ _ valid => ih (by omega) (cycle.mp valid)

omit [Fintype F] [Fintype G] [FiniteDimensional F2 E] in
theorem average_sound (h : 0 < average T D P Q b next)
    (ih : ∀ i U V, 0 < next i U V → Feasible T D U V (2*i)) : Feasible T D P Q (2*b) := by
  by_contra none
  apply (not_le_of_gt h)
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  apply Finset.sum_nonpos
  intro x _
  unfold outcome
  dsimp
  split
  · rename_i pass
    exact le_of_not_gt fun yes => none (lift x.val pass.2 (ih _ _ _ yes))
  exact le_rfl

theorem sound {t : ℕ} (h : 0 < chance T t b D P Q) : Feasible T D P Q (2*b) := by
  induction t generalizing D P Q b with
  | zero =>
    rw [chance] at h
    split at h
    · exact ⟨D, le_rfl, P, le_rfl, Q, le_rfl, by assumption, by simp [price]⟩
    exact (lt_irrefl _ h).elim
  | succ t ih =>
    rw [chance] at h
    split at h
    · exact ⟨D, le_rfl, P, le_rfl, Q, le_rfl, by assumption, by simp [price]⟩
    have some_pos (u v w : ℚ) (e : 0 < (2*u+v+w)/4) : 0 < u ∨ 0 < v ∨ 0 < w := by
      by_contra!; linarith
    rcases some_pos _ _ _ h with a | a | a
    · exact average_sound a fun _ _ _ h' => ih h'
    · exact swap.mp (average_sound a fun _ _ _ h' => swap.mpr (ih h'))
    exact cycle.mp (average_sound a fun _ _ _ h' => cycle.mpr (ih h'))

end

end BinaryTensorFPT.BinaryBox

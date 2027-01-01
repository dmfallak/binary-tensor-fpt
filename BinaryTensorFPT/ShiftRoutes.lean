import BinaryTensorFPT.ShiftSampler

/-! # Binary direction lists for the vanishing-box restriction tree -/

namespace BinaryTensorFPT.ShiftRoutes

open Module BinaryBox

noncomputable section
open scoped Classical

variable {E F G : Type} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G]

abbrev Picks (E F G : Type) [AddCommGroup E] [Module F2 E]
    [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G] :=
  Plane E → Plane F → Plane G → ℕ → Set E

def Early (T : Form E F G) (D : Plane E) (P : Plane F) (Q : Plane G) (b : ℕ) :=
  ∃ U ≤ D, Van T U P Q ∧ price D U ≤ b

def Hit (T : Form E F G) (D : Plane E) (P : Plane F) (Q : Plane G) (b a : ℕ) (S : Set E) :=
  ∀ X ≤ D, price D X ≤ a → ∃ x ∈ S, x ∈ X ∧ ridge b < rk (T x) P Q

def Ready (T : Form E F G) (D : Plane E) (P : Plane F) (Q : Plane G) (b a : ℕ) (S : Set E) :=
  Early T D P Q b ∨ (12 < b ∧ Feasible T D P Q (b - 1)) ∨ Hit T D P Q b a S

def Source (T : Form E F G) (p : Picks E F G) (m : ℕ) :=
  ∀ D P Q b, 0 < b → Ready T D P Q b (b / m) (p D P Q b)

variable {T : Form E F G} {D X : Plane E} {P Y : Plane F} {Q Z : Plane G} {b a : ℕ} {S : Set E}

/-- The support may omit repeated occurrences of a direction. -/
theorem from_bias [Fintype E] [Fintype F] {I : Type} [Fintype I] [Nonempty I] {v : I → E}
    (big : 12 < b) (small : 3 * a ≤ b) (h : Bias D v (1 / 2 ^ (a + ridge b + 6)))
    (inside : ∀ i, v i ∈ D) (support : ∀ i, v i ∈ S ∨ v i = 0) :
    Ready T D P Q b a S := by
  by_cases lower : Feasible T D P Q (b - 1)
  · exact Or.inr (Or.inl ⟨big, lower⟩)
  refine Or.inr (Or.inr ?_)
  intro X sub cost
  obtain ⟨i, x, rank⟩ := useful (by omega) lower h inside sub cost small
  rcases support i with yes | zero
  · exact ⟨_, yes, x, rank⟩
  rw [zero, rank_origin] at rank
  omega

omit [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
theorem short {W : Plane E} (small : b ≤ 12) (sub : W ≤ D) (dim : a < finrank F2 W)
    (test : ∀ x ∈ W, x ≠ 0 → x ∈ S ∧ 0 < rk (T x) P Q) :
    Hit T D P Q b a S := by
  intro X x low
  have e := Submodule.finrank_sup_add_finrank_inf_eq W X
  have l := Submodule.finrank_mono (sup_le sub x)
  have pos : 0 < finrank F2 (W ⊓ X : Plane E) := by unfold price at low; omega
  obtain ⟨w, hw, ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show W ⊓ X ≠ (⊥ : Plane E) by intro z; rw [z, finrank_bot] at pos; omega)
  obtain ⟨s, h⟩ := test w hw.1 ne
  exact ⟨w, s, hw.2, by unfold ridge; omega⟩

def move (T : Form E F G) (P : Plane F) (Q : Plane G) (b : ℕ) (S : Set E) (more : More F G) :=
  ∃ x ∈ S, ridge b < rk (T x) P Q ∧ rk (T x) P Q ≤ b ∧
    more (b - rk (T x) P Q) (rad (T x) P Q) (rad (T x).flip Q P)

def stop (T : Form E F G) (D : Plane E) (P : Plane F) (Q : Plane G) (b : ℕ) :=
  Early T D P Q (2 * b) ∨ Early T.flip P D Q (2 * b) ∨ Early (third T) Q D P (2 * b)

variable {p : Picks E F G} {q : Picks F E G} {s : Picks G E F}

def route (T : Form E F G) (p : Picks E F G) (q : Picks F E G) (s : Picks G E F) :
    ℕ → ℕ → Plane E → Plane F → Plane G → Prop
  | 0, b, D, P, Q => stop T D P Q b
  | t + 1, b, D, P, Q => stop T D P Q b ∨
      (12 < b ∧ route T p q s t (b - 1) D P Q) ∨
      move T P Q b (p D P Q b) (fun i U V => route T p q s t i D U V) ∨
      move T.flip D Q b (q P D Q b) (fun i U V => route T p q s t i U P V) ∨
      move (third T) D P b (s Q D P b) (fun i U V => route T p q s t i U V Q)

omit [FiniteDimensional F2 E] in
private theorem next {more : More F G} (h : Hit T D P Q b (b / 3) S) (x : X ≤ D) (y : Y ≤ P)
    (z : Z ≤ Q) (v : Van T X Y Z) (c : price D X + price P Y + price Q Z ≤ b)
    (cheap : 3 * price D X ≤ b)
    (ih : ∀ i < b, ∀ U V, Feasible T D U V i → more i U V) : move T P Q b S more := by
  obtain ⟨a, ha, u, rank⟩ := h _ x (by omega)
  obtain ⟨bound, child⟩ := residual x y z v c a u
  exact ⟨a, ha, rank, bound, ih _ (by omega) _ _ child⟩

omit [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
private theorem early_more (h : Early T D P Q b) : Early T D P Q (2 * b) := by
  obtain ⟨U, u, v, c⟩ := h
  exact ⟨U, u, v, by omega⟩

private theorem finished (ok : Feasible T D P Q b) (z : b = 0) : stop T D P Q b :=
  Or.inl ⟨D, le_rfl, free (z ▸ ok), by simp [price]⟩

theorem complete (u : Source T p 3) (v : Source T.flip q 3) (w : Source (third T) s 3)
    (t : ℕ) (fuel : b ≤ t) (ok : Feasible T D P Q b) : route T p q s t b D P Q := by
  induction t generalizing b D P Q with
  | zero => exact finished ok (by omega)
  | succ t ih =>
    rw [route]
    by_cases pos : 0 < b
    case neg => exact Or.inl (finished ok (by omega))
    have descend (small : Feasible T D P Q (b - 1)) :=
      ih (b := b - 1) (by omega) small
    rcases u D P Q b pos with fast | ⟨big, sm⟩ | a
    · exact Or.inl (Or.inl (early_more fast))
    · exact Or.inr (Or.inl ⟨big, descend sm⟩)
    rcases v P D Q b pos with fast | ⟨big, sm⟩ | c
    · exact Or.inl (Or.inr (Or.inl (early_more fast)))
    · exact Or.inr (Or.inl ⟨big, descend (swap.mp sm)⟩)
    rcases w Q D P b pos with fast | ⟨big, sm⟩ | d
    · exact Or.inl (Or.inr (Or.inr (early_more fast)))
    · exact Or.inr (Or.inl ⟨big, descend (cycle.mp sm)⟩)
    right
    right
    obtain ⟨X, x, Y, y, Z, z, van, cost⟩ := ok
    by_cases i : 3 * price D X ≤ b
    · exact Or.inl (next a x y z van cost i fun _ _ _ _ f => ih (by omega) f)
    right
    by_cases j : 3 * price P Y ≤ b
    · have flip : Van T.flip Y X Z := fun i hi j hj l hl => van j hj i hi l hl
      exact Or.inl (next c y x z flip (by omega) j fun _ _ _ _ f => ih (by omega) (swap.mp f))
    have rot : Van (third T) Z X Y := fun i hi j hj l hl => van j hj l hl i hi
    exact Or.inr (next d z x y rot (by omega) (by omega) fun _ _ _ _ f => ih (by omega) (cycle.mp f))

omit [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
private theorem early_ok (h : Early T D P Q b) : Feasible T D P Q b := by
  obtain ⟨U, u, v, c⟩ := h
  exact ⟨_, u, P, le_rfl, Q, le_rfl, v, by simpa [price] using c⟩

omit [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
private theorem stop_ok (h : stop T D P Q b) : Feasible T D P Q (2 * b) := by
  rcases h with h | h | h
  · exact early_ok h
  · exact swap.mp (early_ok h)
  exact cycle.mp (early_ok h)

theorem sound {t : ℕ} (h : route T p q s t b D P Q) : Feasible T D P Q (2 * b) := by
  induction t generalizing b D P Q with
  | zero => exact stop_ok h
  | succ t ih =>
    rw [route] at h
    rcases h with h | ⟨_, sm⟩ | ⟨x, _, _, le, child⟩ | ⟨x, _, _, le, child⟩ | ⟨x, _, _, le, child⟩
    · exact stop_ok h
    · obtain ⟨X, x, Y, y, Z, z, v, c⟩ := ih sm
      exact ⟨X, x, Y, y, Z, z, v, by omega⟩
    · exact lift x le (ih child)
    · exact swap.mp (lift x le (swap.mpr (ih child)))
    exact cycle.mp (lift x le (cycle.mpr (ih child)))

end

end BinaryTensorFPT.ShiftRoutes

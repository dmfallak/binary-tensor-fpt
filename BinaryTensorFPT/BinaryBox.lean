import BinaryTensorFPT.Prelude

/-! # Binary kernel restrictions for ordinary vanishing boxes -/

namespace BinaryTensorFPT.BinaryBox

open Module

noncomputable section

variable {E F G : Type} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G]
  [FiniteDimensional F2 F] [FiniteDimensional F2 G]

abbrev Mat (F G : Type) [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G] :=
  F →ₗ[F2] Dual F2 G

abbrev Form (E F G : Type) [AddCommGroup E] [Module F2 E]
    [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G] :=
  E →ₗ[F2] Mat F G

abbrev rk (M : Mat F G) (P : Plane F) (Q : Plane G) := matRank M P Q

/-- Cost relative to the current space. -/
def price (P X : Plane F) := finrank F2 P - finrank F2 X

variable {P Y : Plane F} {Q Z : Plane G} {A : Mat F G}

theorem price_top (Y : Plane F) : price ⊤ Y = codim Y := by
  have := Y.finrank_quotient_add_finrank
  rw [price, finrank_top, codim]
  omega

theorem price_add {D : Plane F} (h : Y ≤ D) (k : D ≤ P) :
    price P D + price D Y = price P Y := by
  have := Submodule.finrank_mono h
  have := Submodule.finrank_mono k
  unfold price
  omega

theorem step_cost (A : Mat F G) (P : Plane F) (Q : Plane G) :
    price P (rad A P Q) + price Q (rad A.flip Q P) = 2 * rk A P Q := by
  change rk A P Q + rk A.flip Q P = _
  unfold rk
  rw [rank_flip, two_mul]

private theorem payment {R : Plane F} (y : Y ≤ P) (r : R ≤ P) :
    loss P R Y + price R (Y ⊓ R) = price P Y := by
  have := Submodule.finrank_mono (sup_le y r)
  have := Submodule.finrank_mono (show Y ⊓ R ≤ R from inf_le_right)
  have := Submodule.finrank_sup_add_finrank_inf_eq Y R
  unfold loss price
  rw [inf_eq_right.mpr y]
  omega

/-- The unknown witness pays at least one unit per two equations imposed. -/
theorem step_drop (y : Y ≤ P) (z : Z ≤ Q) (v : zeroOn A Y Z) :
    rk A P Q + price (rad A P Q) (Y ⊓ rad A P Q) +
      price (rad A.flip Q P) (Z ⊓ rad A.flip Q P) ≤ price P Y + price Q Z := by
  have := payment y (show rad A P Q ≤ P from inf_le_left)
  have := payment z (show rad A.flip Q P ≤ Q from inf_le_left)
  have := rank_loss (P := P) (Q := Q) v
  unfold rk
  omega

omit [FiniteDimensional F2 G] in
/-- A translation controls the rank left on both kernels. -/
theorem rank_pair (A B : Mat F G) (P : Plane F) (Q : Plane G) :
    rk A P Q + 2 * rk B (rad A P Q) (rad A.flip Q P) ≤ rk B P Q + rk (B+A) P Q := by
  let R := rad A P Q
  let S := rad A.flip Q P
  let C := rad B P Q
  let D := rad (B+A) P Q
  let L := rad B R S
  have c : C ≤ P := inf_le_left
  have d : D ≤ P := inf_le_left
  have r : R ≤ P := inf_le_left
  have s : S ≤ Q := inf_le_left
  have both : C ⊓ D ≤ L := by
    intro x hx
    have b := mem_rad.mp hx.1
    have f := mem_rad.mp hx.2
    refine mem_rad.mpr ⟨mem_rad.mpr ⟨b.1, fun t ht => ?_⟩, fun t ht => b.2 t (s ht)⟩
    have h := f.2 t ht
    simpa only [LinearMap.add_apply, b.2 t ht, zero_add] using h
  have either : R ⊓ (C ⊔ D) ≤ L := by
    intro x hx
    refine mem_rad.mpr ⟨hx.1, ?_⟩
    intro t ht
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hx.2
    have f := mem_rad.mp hw
    have zero : A w t = 0 := (mem_rad.mp ht).2 w f.1
    have h := f.2 t (s ht)
    rw [map_add, LinearMap.add_apply, (mem_rad.mp hu).2 t (s ht), zero_add]
    simpa only [LinearMap.add_apply, zero, add_zero] using h
  have := Submodule.finrank_mono r
  have := Submodule.finrank_mono c
  have := Submodule.finrank_mono d
  have := Submodule.finrank_mono both
  have := Submodule.finrank_mono either
  have := Submodule.finrank_mono (sup_le r (sup_le c d))
  have := Submodule.finrank_mono (show L ≤ R from inf_le_left)
  have := Submodule.finrank_sup_add_finrank_inf_eq C D
  have := Submodule.finrank_sup_add_finrank_inf_eq R (C ⊔ D)
  change finrank F2 P - finrank F2 R + 2 * (finrank F2 R - finrank F2 L) ≤
    finrank F2 P - finrank F2 C + (finrank F2 P - finrank F2 D)
  omega

variable [Fintype E]

/-- Sum of ranks of all binary contractions on the indicated rectangle. -/
def total (T : Form E F G) (P : Plane F) (Q : Plane G) := ∑ x, rk (T x) P Q

omit [FiniteDimensional F2 G] in
theorem translate (T : Form E F G) (a : E) (P : Plane F) (Q : Plane G) :
    Fintype.card E * rk (T a) P Q +
      2 * total T (rad (T a) P Q) (rad (T a).flip Q P) ≤ 2 * total T P Q := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ => rank_pair (T a) (T x) P Q
  have e : (∑ x, rk (T x + T a) P Q) = total T P Q := by
    simp_rw [← map_add]
    exact Equiv.sum_comp (Equiv.addRight a) (fun x => rk (T x) P Q)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
    smul_eq_mul, Finset.card_univ, ← Finset.mul_sum, e] at h
  rw [two_mul (total T P Q)]
  exact h

/-- A simultaneous vanishing rectangle costs at most four times the mean
binary contraction rank. The proof only restricts to binary kernels. -/
theorem rectangle (T : Form E F G) (P : Plane F) (Q : Plane G) :
    ∃ Y ≤ P, ∃ Z ≤ Q, (∀ x, zeroOn (T x) Y Z) ∧
      Fintype.card E * (price P Y + price Q Z) ≤ 4 * total T P Q := by
  by_cases done : ∀ x, rk (T x) P Q = 0
  · refine ⟨P, le_rfl, Q, le_rfl, ?_, by simp [price]⟩
    intro x y hy z hz
    have e : rad (T x) P Q = P := by
      have h := done x
      unfold rk matRank at h
      exact Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    exact (mem_rad.mp (show y ∈ rad (T x) P Q by rwa [e])).2 z hz
  push Not at done
  obtain ⟨a, ha⟩ := done
  let R := rad (T a) P Q
  let S := rad (T a).flip Q P
  have r : R ≤ P := inf_le_left
  have s : S ≤ Q := inf_le_left
  obtain ⟨Y, y, Z, z, van, pay⟩ := rectangle T R S
  refine ⟨Y, y.trans r, Z, z.trans s, van, ?_⟩
  have eq : price P Y + price Q Z = 2 * rk (T a) P Q + (price R Y + price S Z) := by
    rw [← price_add y r, ← price_add z s, ← step_cost]
    unfold R S
    ac_rfl
  rw [eq, Nat.mul_add, Nat.mul_left_comm (Fintype.card E) 2]
  have h : Fintype.card E * rk (T a) P Q + 2 * total T R S ≤ 2 * total T P Q :=
    translate T a P Q
  omega
termination_by finrank F2 P
decreasing_by
  unfold rk matRank at ha
  unfold R
  omega

open scoped Classical

/-- At least a seventh of the contractions attain one eighth of the
optimal price in the two remaining arguments. -/
theorem many (T : Form E F G) (P : Plane F) (Q : Plane G) {d : ℕ}
    (pos : 0 < d) (upper : ∀ x, rk (T x) P Q ≤ d)
    (lower : ∀ Y ≤ P, ∀ Z ≤ Q, (∀ x, zeroOn (T x) Y Z) → d ≤ price P Y + price Q Z) :
    Fintype.card E ≤ 7 * (Finset.univ.filter fun x => d ≤ 8 * rk (T x) P Q).card := by
  obtain ⟨Y,y,Z,z,v,h⟩ := rectangle T P Q
  have low : Fintype.card E * d ≤ 4 * total T P Q :=
    (Nat.mul_le_mul_left _ (lower Y y Z z v)).trans h
  have bound : 8 * total T P Q ≤
      Fintype.card E * d + (Finset.univ.filter fun x => d ≤ 8 * rk (T x) P Q).card * (7*d) := by
    unfold total
    rw [Finset.mul_sum, ← Finset.card_univ, ← smul_eq_mul, ← smul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_const, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun x _ => by have := upper x; split <;> omega
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc, Nat.mul_left_comm]
  omega

variable [FiniteDimensional F2 E]

theorem card_formula (P : Plane E) : Fintype.card P = 2 ^ finrank F2 P := by
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := F2) (V := ↥P)]
  exact congrArg (· ^ finrank F2 P) (show Nat.card F2 = 2 by
    rw [Nat.card_eq_fintype_card]; exact ZMod.card 2)

theorem card_factor {X D : Plane E} (x : X ≤ D) :
    Fintype.card D = 2 ^ price D X * Fintype.card X := by
  rw [card_formula, card_formula, ← pow_add, price, Nat.sub_add_cancel (Submodule.finrank_mono x)]

omit [Fintype E] in
/-- The probe map can be chosen after inspecting a proposed witness.
The preimage count remains valid for dependent probes. -/
theorem profile {W : Type} [AddCommGroup W] [Module F2 W] [FiniteDimensional F2 W] [Fintype W]
    (T : Form E F G) (f : W →ₗ[F2] E) (X : Plane E) (Y : Plane F) (Z : Plane G)
    (van : VanishingBox (fun x y z => T x y z) X Y Z) :
    2 ^ (finrank F2 W - codim X) ≤
      (Finset.univ.filter fun w => rk (T (f w)) ⊤ ⊤ ≤ codim Y + codim Z).card := by
  let B := X.comap f
  have count : 2 ^ (finrank F2 W - codim X) ≤ Fintype.card B := by
    rw [card_formula]
    apply Nat.pow_le_pow_right (by decide)
    have e := B.finrank_quotient_add_finrank
    have u : codim B ≤ codim X := codim_comap_le _ _
    unfold codim at u ⊢
    omega
  rw [Fintype.card_subtype (fun w => w ∈ B)] at count
  apply count.trans
  apply Finset.card_le_card
  intro w hw
  have h : f w ∈ X := (Finset.mem_filter.mp hw).2
  have step := step_drop (P := ⊤) (Q := ⊤) (A := T (f w)) (Y := Y) (Z := Z) le_top le_top (van _ h)
  rw [price_top, price_top] at step
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩

end

end BinaryTensorFPT.BinaryBox

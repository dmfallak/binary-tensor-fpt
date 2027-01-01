import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Minimal binary linear algebra, slice-rank bounds, and linear rounding prelude

Contains strictly the shared finite-dimensional `𝔽₂` vector-space primitives used
across the binary 3-tensor slice-rank and geometric-rank modules:
- `F2 := ZMod 2`, additive character `bitSign`, and `codim`
- bilinear radicals, restricted matrix rank, `rank_flip`, and `rank_loss`
- vanishing boxes `VanishingBox` and `SliceRankBounds`
- uniform-marginal linear weight rounding (`FlagLinear.bill`, `mass`, `round`)
-/

namespace BinaryTensorFPT

open Module

/-- The binary field `𝔽₂`. -/
abbrev F2 := ZMod 2

theorem f2_add_self (a : F2) : a + a = 0 := by revert a; decide

theorem f2_eq_zero_or_one (a : F2) : a = 0 ∨ a = 1 := by revert a; decide

theorem vec_add_self {V : Type*} [AddCommGroup V] [Module F2 V] (v : V) : v + v = 0 := by
  have h2 : (2 : F2) = 0 := by decide
  have h : (2 : F2) • v = v + v := by
    rw [show (2 : F2) = 1 + 1 by decide, add_smul, one_smul]
  rw [← h, h2, zero_smul]

/-- Additive character `χ(a) = (-1)^a ∈ {1, -1}` on `𝔽₂`. -/
def bitSign (a : F2) : ℤ := if a = 0 then 1 else -1

theorem bitSign_zero : bitSign 0 = 1 := rfl

theorem bitSign_one : bitSign 1 = -1 := by decide

theorem bitSign_add (a b : F2) : bitSign (a + b) = bitSign a * bitSign b := by
  revert a b; decide

/-- Codimension of a subspace `U ≤ V` over `𝔽₂`. -/
noncomputable def codim {V : Type*} [AddCommGroup V] [Module F2 V] (U : Submodule F2 V) : ℕ :=
  finrank F2 (V ⧸ U)

theorem codim_comap_le {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module F2 V] [Module F2 W] [FiniteDimensional F2 V] [FiniteDimensional F2 W]
    (L : V →ₗ[F2] W) (U : Submodule F2 W) :
    codim (U.comap L) ≤ codim U := by
  unfold codim
  let f : (V ⧸ U.comap L) →ₗ[F2] (W ⧸ U) :=
    Submodule.liftQ (U.comap L) (U.mkQ.comp L) (fun x hx => by
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hx)
  have hker : LinearMap.ker f = ⊥ := by
    rw [eq_bot_iff]
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | _ x =>
      simp only [f, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.liftQ_apply,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact hq
  exact LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hker)

theorem codim_inf_le_add {V : Type*} [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (U W : Submodule F2 V) :
    codim (U ⊓ W) ≤ codim U + codim W := by
  unfold codim
  have h1 := Submodule.finrank_quotient_add_finrank U
  have h2 := Submodule.finrank_quotient_add_finrank W
  have h3 := Submodule.finrank_quotient_add_finrank (U ⊓ W)
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hsup : finrank F2 (U ⊔ W : Submodule F2 V) ≤ finrank F2 V := Submodule.finrank_le _
  omega

/-- Subspaces over `𝔽₂`. -/
abbrev Plane (V : Type) [AddCommGroup V] [Module F2 V] := Submodule F2 V

/-- A vanishing box `X × Y × Z` for a trilinear map `T : E × F × G → 𝔽₂`. -/
def VanishingBox {E F G : Type} [AddCommGroup E] [Module F2 E]
    [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G]
    (T : E → F → G → F2) (X : Plane E) (Y : Plane F) (Z : Plane G) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, T x y z = 0

/-- Lower and upper bounds on binary slice rank (minimal vanishing-box total codimension). -/
structure SliceRankBounds {l m n : ℕ}
    (R : (Fin l → F2) → (Fin m → F2) → (Fin n → F2) → F2) (a b : ℕ) : Prop where
  lower : ∀ (X : Submodule F2 (Fin l → F2)) (Y : Submodule F2 (Fin m → F2))
    (Z : Submodule F2 (Fin n → F2)), (∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, R x y z = 0) →
    a ≤ codim X + codim Y + codim Z
  upper : ∃ (X : Submodule F2 (Fin l → F2)) (Y : Submodule F2 (Fin m → F2))
    (Z : Submodule F2 (Fin n → F2)), codim X + codim Y + codim Z ≤ b ∧
    ∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Z, R x y z = 0

section BilinearRank

noncomputable section

variable {V W : Type} [AddCommGroup V] [Module F2 V] [AddCommGroup W] [Module F2 W]
  [FiniteDimensional F2 V] [FiniteDimensional F2 W]

/-- Codimension lost by intersecting `P` with `X` modulo a radical `K`. -/
def loss (P K X : Plane V) : ℕ :=
  finrank F2 P - finrank F2 ↥(P ⊓ X ⊔ K)

/-- Left radical of a bilinear form `M : V →ₗ W*` restricted to `P × Q`. -/
def rad (M : V →ₗ[F2] Dual F2 W) (P : Plane V) (Q : Plane W) : Plane V :=
  P ⊓ Q.dualAnnihilator.comap M

variable {M : V →ₗ[F2] Dual F2 W} {P X : Plane V} {Q Y : Plane W}

omit [FiniteDimensional F2 V] [FiniteDimensional F2 W] in
theorem mem_rad {x : V} : x ∈ rad M P Q ↔ x ∈ P ∧ ∀ y ∈ Q, M x y = 0 :=
  and_congr_right fun _ => Submodule.mem_dualAnnihilator _

def zeroOn (M : V →ₗ[F2] Dual F2 W) (X : Plane V) (Y : Plane W) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, M x y = 0

theorem rad_dimension (x : X ≤ P) (y : Y ≤ Q) (v : zeroOn M X Y) :
    finrank F2 X + finrank F2 Y ≤ finrank F2 (rad M P Q) + finrank F2 Q := by
  let N := Y.comap Q.subtype
  let C := (Q.subtype.dualMap.comp M).domRestrict X
  have sub : C.range ≤ N.dualAnnihilator := by
    rintro _ ⟨u, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun w hw => v _ u.property _ hw
  have a := (Submodule.finrank_mono sub).trans_eq (Subspace.quotEquivAnnihilator N).finrank_eq.symm
  have b : finrank F2 C.ker ≤ finrank F2 (rad M P Q) := by
    let f := (X.subtype.domRestrict C.ker).codRestrict (rad M P Q) fun u =>
      mem_rad.mpr ⟨x u.val.property, fun w hw =>
        DFunLike.congr_fun (LinearMap.mem_ker.mp u.property) (⟨w, hw⟩ : Q)⟩
    exact LinearMap.finrank_le_finrank_of_injective (f := f)
      fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun z : rad M P Q => z.val) e))
  have c : finrank F2 Y ≤ finrank F2 N := by
    let f := (Submodule.inclusion y).codRestrict N fun u => u.property
    exact LinearMap.finrank_le_finrank_of_injective (f := f)
      fun _ _ e => Subtype.ext (congrArg (fun t : N => t.val.val) e)
  have := C.finrank_range_add_finrank_ker
  have := Submodule.finrank_quotient_add_finrank N
  omega

/-- Restricted rank of `M` on `P × Q`. -/
def matRank (M : V →ₗ[F2] Dual F2 W) (P : Plane V) (Q : Plane W) : ℕ :=
  finrank F2 P - finrank F2 (rad M P Q)

theorem rank_flip : matRank M.flip Q P = matRank M P Q := by
  have a := rad_dimension (P := P) (Q := Q) le_rfl (show rad M.flip Q P ≤ Q from inf_le_left)
    (M := M) (fun x hx _ hy => (mem_rad.mp hy).2 x hx)
  have b := rad_dimension (P := Q) (Q := P) le_rfl (show rad M P Q ≤ P from inf_le_left)
    (M := M.flip) (fun y hy _ hx => (mem_rad.mp hx).2 y hy)
  change finrank F2 Q + finrank F2 (rad M P Q) ≤ finrank F2 (rad M.flip Q P) + _ at b
  unfold matRank
  omega

theorem rank_loss (v : zeroOn M X Y) :
    matRank M P Q ≤ loss P (rad M P Q) X + loss Q (rad M.flip Q P) Y := by
  have zb : zeroOn M (P ⊓ X ⊔ rad M P Q) (Q ⊓ Y ⊔ rad M.flip Q P) := by
    intro u hu w hw
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hu
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hw
    have t₀ := (mem_rad.mp ht).2 (a + b) (Q.add_mem ha.1 (mem_rad.mp hb).1)
    have s₀ : M s b = 0 := (mem_rad.mp hb).2 s hs.1
    rw [map_add M, LinearMap.add_apply, t₀, map_add, s₀, v s hs.2 a ha.2, add_zero, add_zero]
  have := rad_dimension (P := P) (Q := Q) (sup_le inf_le_left inf_le_left)
    (sup_le inf_le_left inf_le_left) zb
  unfold loss matRank
  unfold rad at *
  omega

end

end BilinearRank

namespace FlagLinear

noncomputable section

variable {l m n d : ℕ}

def swap (u : Fin (2 * d)) : Fin (2 * d) :=
  if h : u.val < d then ⟨u.val + d, by omega⟩ else ⟨u.val - d, by omega⟩

def last (u : Fin (2 * d)) : Fin (2 * d) :=
  if h : u.val < d then ⟨2 * d - 2 - 2 * u.val, by omega⟩
  else ⟨2 * d - 1 - 2 * (u.val - d), by omega⟩

theorem swap_twice : Function.Involutive (@swap d) := by
  intro u
  apply Fin.ext
  by_cases h : u.val < d
  · have h' : ¬ (swap u).val < d := by simp [swap, h]
    rw [swap, dite_eq_right h']
    change (swap u).val - d = u.val
    simp [swap, h]
  · have h' : (swap u).val < d := by simp only [swap, h, ↓reduceDIte]; omega
    rw [swap, dite_eq_left h']
    change (swap u).val + d = u.val
    simp [swap, h, Nat.sub_add_cancel (le_of_not_gt h)]

theorem last_inj : Function.Injective (@last d) := by
  intro u v eq
  apply Fin.ext
  have a := congrArg Fin.val eq
  simp only [last] at a
  split_ifs at a <;> simp only at a <;> omega

theorem draw (u : Fin (2 * d)) : u.val + (swap u).val + (last u).val < 3 * d := by
  simp only [swap, last]
  split_ifs <;> simp only <;> omega

def bill (w : Fin l → ℕ) (i : ℕ) := ∑ j, if i < 3 * w j then 1 else 0

theorem expected (w : Fin l → ℕ) :
    (∑ u : Fin (2 * d), bill w u.val) ≤ 3 * ∑ j, w j := by
  rw [bill_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  let A := Finset.univ.filter fun u : Fin (2 * d) => u.val < 3 * w j
  have incl : A.image Fin.val ⊆ Finset.range (3 * w j) := by
    intro i hi
    obtain ⟨u, h, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp h).2
  have h := Finset.card_le_card incl
  rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h
  exact h
where
  bill_sum : (∑ u : Fin (2 * d), bill w u.val) =
      ∑ j, ∑ u : Fin (2 * d), if u.val < 3 * w j then 1 else 0 := Finset.sum_comm

def mass (a : Fin l → ℕ) (b : Fin m → ℕ) (c : Fin n → ℕ) :=
  (∑ i, a i) + (∑ j, b j) + ∑ k, c k

theorem round (pos : 0 < d) (a : Fin l → ℕ) (b : Fin m → ℕ) (c : Fin n → ℕ) :
    ∃ i j k : ℕ, i + j + k < 3 * d ∧ 2 * d * (bill a i + bill b j + bill c k) ≤ 3 * mass a b c := by
  let f (u : Fin (2 * d)) := bill a u.val + bill b (swap u).val + bill c (last u).val
  have e₂ : (∑ u : Fin (2 * d), bill b (swap u).val) ≤ 3 * ∑ j, b j :=
    (Fintype.sum_equiv (swap_twice.toPerm swap) _ (fun u => bill b u.val)
      (fun _ => rfl)).le.trans (expected b)
  let perm := Equiv.ofBijective (@last d) (Finite.injective_iff_bijective.mp last_inj)
  have e₃ : (∑ u : Fin (2 * d), bill c (last u).val) ≤ 3 * ∑ j, c j :=
    (Fintype.sum_equiv perm _ (fun u => bill c u.val)
      (fun _ => rfl)).le.trans (expected c)
  have bound : ∑ u, f u ≤ 3 * mass a b c := by
    simp only [f, Finset.sum_add_distrib, mass, mul_add]
    exact Nat.add_le_add (Nat.add_le_add (expected a) e₂) e₃
  have live : (Finset.univ : Finset (Fin (2 * d))).Nonempty := ⟨⟨0, by omega⟩, by simp⟩
  obtain ⟨u, _, small⟩ := Finset.exists_min_image _ f live
  refine ⟨_, _, _, draw u, ?_⟩
  simpa only [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin, f] using
    (Finset.sum_le_sum (s := Finset.univ) small).trans bound

end

end FlagLinear

end BinaryTensorFPT

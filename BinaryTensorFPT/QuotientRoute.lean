import BinaryTensorFPT.RankQuotient
import BinaryTensorFPT.DirectionSource

/-! # Composed quotient reduction and deterministic binary direction search -/

namespace BinaryTensorFPT.QuotientRoute

open Module BinaryBox RankQuotient ShiftRoutes

noncomputable section
open scoped Classical

variable {E F G : Type} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G]
  {T : Form E F G} {b k : ℕ}

omit [FiniteDimensional F2 G] in
private theorem small_third_flip (T : Form E F G) (z : G) (k : ℕ) :
    small (third T.flip) z k ↔ small (third T) z k := by
  have eq : third T.flip z = (third T z).flip := by
    ext y x
    rfl
  unfold small rk
  rw [eq, rank_flip]

omit [FiniteDimensional F2 E] in
private theorem small_flip_third (T : Form E F G) (x : E) (k : ℕ) :
    small (third T).flip x k ↔ small T x k := by
  have eq : (third T).flip x = (T x).flip := by
    ext z y
    rfl
  unfold small rk
  rw [eq, rank_flip]

omit [FiniteDimensional F2 F] in
private theorem small_third_third (T : Form E F G) (y : F) (k : ℕ) :
    small (third (third T)) y k ↔ small T.flip y k := by
  have eq : third (third T) y = (T.flip y).flip := by
    ext z x
    rfl
  unfold small rk
  rw [eq, rank_flip]

omit [FiniteDimensional F2 G] in
private theorem generated_third_flip {Q : Plane G} (h : generated (third T) Q k) :
    generated (third T.flip) Q k :=
  fun X test => h X fun z hz lo => test z hz ((small_third_flip T z k).mpr lo)

omit [FiniteDimensional F2 E] in
private theorem generated_flip_third {D : Plane E} (h : generated T D k) :
    generated (third T).flip D k :=
  fun X test => h X fun x hx lo => test x hx ((small_flip_third T x k).mpr lo)

omit [FiniteDimensional F2 F] in
private theorem generated_third_third {P : Plane F} (h : generated T.flip P k) :
    generated (third (third T)) P k :=
  fun X test => h X fun y hy lo => test y hy ((small_third_third T y k).mpr lo)

/-- Under `Feasible T ⊤ ⊤ ⊤ b`, the span of low-rank directions admits a complement
of dimension at most `b`. -/
theorem splitting_exists (h : Feasible T ⊤ ⊤ ⊤ b) :
    ∃ L H : Plane E, generated T L b ∧ L ⊔ H = ⊤ ∧ finrank F2 H ≤ b := by
  let L : Plane E := Submodule.span F2 {v : E | small T v b}
  obtain ⟨H, hc⟩ := L.exists_isCompl
  refine ⟨L, H, ?_, hc.sup_eq_top, ?_⟩
  · intro X test
    exact Submodule.span_le.mpr fun v hv => test v (Submodule.subset_span hv) hv
  obtain ⟨X, _, Y, _, Z, _, van, cost⟩ := h
  rw [price_top, price_top, price_top] at cost
  have hXL : X ≤ L := fun x hx =>
    Submodule.subset_span (witness van (by omega) x hx)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq L H
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
  have h2 := Submodule.finrank_mono hXL
  have h3 := X.finrank_quotient_add_finrank
  unfold codim at cost
  omega

omit [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
/-- Every retained plane splits as its flattening radical plus an active complement. -/
theorem radical_exists (T : Form E F G) (D : Plane E) (P : Plane F) (Q : Plane G) :
    ∃ R A : Plane E, R ⊔ A = D ∧ R ⊓ A = ⊥ ∧ Van T R P Q ∧
      ∀ u ∈ D, (∀ y ∈ P, ∀ z ∈ Q, T u y z = 0) → u ∈ R := by
  let R : Plane E :=
    { carrier := {u | u ∈ D ∧ ∀ y ∈ P, ∀ z ∈ Q, T u y z = 0}
      zero_mem' := ⟨D.zero_mem, fun y _ z _ => by simp⟩
      add_mem' := fun ha hb => ⟨D.add_mem ha.1 hb.1, fun y hy z hz => by
        simp [ha.2 y hy z hz, hb.2 y hy z hz]⟩
      smul_mem' := fun c _ ha => ⟨D.smul_mem c ha.1, fun y hy z hz => by
        simp [ha.2 y hy z hz]⟩ }
  have hRD : R ≤ D := fun _ hu => hu.1
  let R' : Submodule F2 D := R.comap D.subtype
  obtain ⟨A', hc⟩ := R'.exists_isCompl
  let A : Plane E := A'.map D.subtype
  have hmapR : R'.map D.subtype = R := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr hRD]
  refine ⟨R, A, ?_, ?_, fun u hu y hy z hz => hu.2 y hy z hz, fun u hu hvan => ⟨hu, hvan⟩⟩
  · rw [← hmapR, ← Submodule.map_sup, hc.sup_eq_top, Submodule.map_top, Submodule.range_subtype]
  · rw [← hmapR, ← Submodule.map_inf _ (Submodule.injective_subtype D), hc.inf_eq_bot,
      Submodule.map_bot]

/-- Composed quotient reduction and deterministic binary direction search.
Any valid low-rank splittings and radical complements yield active spaces of
dimension at most `limit b = b + 2 b² (b + 1)` on which `route`
succeeds with `directions 3`, and any accepting route lifts unconditionally
to a vanishing box of total codimension at most `2 * b`. -/
theorem binary
    {L₁ H₁ : Plane E} {L₂ H₂ : Plane F} {L₃ H₃ : Plane G}
    {R₁ A : Plane E} {R₂ B : Plane F} {R₃ C : Plane G}
    (g₁ : generated T L₁ b) (s₁ : L₁ ⊔ H₁ = ⊤)
    (g₂ : generated T.flip L₂ b) (s₂ : L₂ ⊔ H₂ = ⊤)
    (g₃ : generated (third T) L₃ b) (s₃ : L₃ ⊔ H₃ = ⊤)
    (d₁ : R₁ ⊔ A = retained T L₁ H₁ b) (a₁ : R₁ ⊓ A = ⊥)
    (r₁ : Van T R₁ (retained T.flip L₂ H₂ b) (retained (third T) L₃ H₃ b))
    (m₁ : ∀ u ∈ retained T L₁ H₁ b,
      (∀ y ∈ retained T.flip L₂ H₂ b, ∀ z ∈ retained (third T) L₃ H₃ b, T u y z = 0) → u ∈ R₁)
    (d₂ : R₂ ⊔ B = retained T.flip L₂ H₂ b) (a₂ : R₂ ⊓ B = ⊥)
    (r₂ : Van T (retained T L₁ H₁ b) R₂ (retained (third T) L₃ H₃ b))
    (m₂ : ∀ y ∈ retained T.flip L₂ H₂ b,
      (∀ u ∈ retained T L₁ H₁ b, ∀ z ∈ retained (third T) L₃ H₃ b, T u y z = 0) → y ∈ R₂)
    (d₃ : R₃ ⊔ C = retained (third T) L₃ H₃ b) (a₃ : R₃ ⊓ C = ⊥)
    (r₃ : Van T (retained T L₁ H₁ b) (retained T.flip L₂ H₂ b) R₃)
    (m₃ : ∀ z ∈ retained (third T) L₃ H₃ b,
      (∀ u ∈ retained T L₁ H₁ b, ∀ y ∈ retained T.flip L₂ H₂ b, T u y z = 0) → z ∈ R₃) :
    let D := retained T L₁ H₁ b
    let P := retained T.flip L₂ H₂ b
    let Q := retained (third T) L₃ H₃ b
    let paid := codim D + codim P + codim Q
    (Feasible T ⊤ ⊤ ⊤ b →
      paid ≤ b ∧
      finrank F2 A ≤ limit b ∧ finrank F2 B ≤ limit b ∧ finrank F2 C ≤ limit b ∧
      route T (directions 3) (directions 3) (directions 3) (b - paid) (b - paid) A B C) ∧
    (paid ≤ b → ∀ p q s t, route T p q s t (b - paid) A B C → Feasible T ⊤ ⊤ ⊤ (2 * b)) := by
  dsimp only
  set D := retained T L₁ H₁ b
  set P := retained T.flip L₂ H₂ b
  set Q := retained (third T) L₃ H₃ b
  set paid := codim D + codim P + codim Q
  constructor
  · intro h
    obtain ⟨X, _, Y, _, Z, _, van, cost⟩ := h
    rw [price_top, price_top, price_top] at cost
    have hXD : X ≤ D :=
      preserve g₁ s₁ (by omega) (witness van (by omega))
    have van₂ : Van T.flip Y X Z := fun y hy x hx z hz => van x hx y hy z hz
    have hYP : Y ≤ P :=
      preserve g₂ s₂ (by omega) (witness van₂ (by omega))
    have van₃ : Van (third T) Z X Y := fun z hz x hx y hy => van x hx y hy z hz
    have hZQ : Z ≤ Q :=
      preserve g₃ s₃ (by omega) (witness van₃ (by omega))
    have gp : generated T.flip P (b * (b + 1)) := retained_generated g₂
    have gq : generated (third T) Q (b * (b + 1)) := retained_generated g₃
    have gd : generated T D (b * (b + 1)) := retained_generated g₁
    have hA : finrank F2 A ≤ limit b :=
      dimension hXD hYP hZQ van (by omega) (by omega) (by omega) gp gq m₁ d₁ a₁
    have hB : finrank F2 B ≤ limit b :=
      dimension (T := T.flip) hYP hXD hZQ van₂ (by omega) (by omega) (by omega)
        gd (generated_third_flip gq)
        (fun y hy h0 => m₂ y hy fun u hu z hz => h0 u hu z hz) d₂ a₂
    have hC : finrank F2 C ≤ limit b :=
      dimension (T := third T) hZQ hXD hYP van₃ (by omega) (by omega) (by omega)
        (generated_flip_third gd) (generated_third_third gp)
        (fun z hz h0 => m₃ z hz fun u hu y hy => h0 u hu y hy) d₃ a₃
    have hAD : A ≤ D := le_sup_right.trans d₁.le
    have hBP : B ≤ P := le_sup_right.trans d₂.le
    have hCQ : C ≤ Q := le_sup_right.trans d₃.le
    obtain ⟨hpaid, hchild⟩ := child hXD hYP hZQ hAD hBP hCQ van cost
    exact ⟨hpaid, hA, hB, hC, (ShiftRoutes.binary hchild).1⟩
  · intro hpaid p q s t path
    exact restore d₁ d₂ d₃ a₁ a₂ a₃ r₁ r₂ r₃ hpaid (ShiftRoutes.sound path)

private theorem log2_mono {m n : ℕ} (h : m ≤ n) : m.log2 ≤ n.log2 := by
  by_cases hm : m = 0
  · subst hm; exact Nat.zero_le _
  have h1 : 2 ^ m.log2 ≤ m := (Nat.le_log2 hm).mp le_rfl
  have h2 : n ≠ 0 := by omega
  exact (Nat.le_log2 h2).mpr (h1.trans h)

omit [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
/-- Every direction list queried inside an active quotient plane of dimension at most `limit b`
has cardinality bounded purely as a function of `b`, independent of ambient slot dimensions. -/
theorem direction_card_bound {A U : Plane E} (hA : finrank F2 A ≤ limit b) (hUA : U ≤ A)
    (k : ℕ) :
    Nat.card (Set.range (vectors U k (k / 3))) ≤ 2 ^ (2 * degree (limit b) k (k / 3)) := by
  apply (ShiftRoutes.size U k (k / 3)).trans
  apply Nat.pow_le_pow_right (by decide)
  apply Nat.mul_le_mul_left 2
  unfold degree
  have hd : finrank F2 U ≤ limit b := (Submodule.finrank_mono hUA).trans hA
  have hl := log2_mono hd
  omega

/-- Pure existential summary: any binary 3-tensor of slice rank at most `b` admits an active
quotient `(A, B, C)` of dimension at most `b + 2 b² (b + 1)` per slot on which `route`
with `directions 3` accepts and lifts back to a vanishing box of total codimension at most `2 b`. -/
theorem binary_exists (h : Feasible T ⊤ ⊤ ⊤ b) :
    ∃ (D : Plane E) (P : Plane F) (Q : Plane G)
      (A : Plane E) (B : Plane F) (C : Plane G),
      A ≤ D ∧ B ≤ P ∧ C ≤ Q ∧
      codim D + codim P + codim Q ≤ b ∧
      finrank F2 A ≤ limit b ∧ finrank F2 B ≤ limit b ∧ finrank F2 C ≤ limit b ∧
      route T (directions 3) (directions 3) (directions 3)
        (b - (codim D + codim P + codim Q)) (b - (codim D + codim P + codim Q)) A B C ∧
      Feasible T ⊤ ⊤ ⊤ (2 * b) := by
  obtain ⟨L₁, H₁, g₁, s₁, _⟩ := splitting_exists h
  obtain ⟨L₂, H₂, g₂, s₂, _⟩ := splitting_exists (swap.mpr h)
  obtain ⟨L₃, H₃, g₃, s₃, _⟩ := splitting_exists (cycle.mpr h)
  set D := retained T L₁ H₁ b
  set P := retained T.flip L₂ H₂ b
  set Q := retained (third T) L₃ H₃ b
  obtain ⟨R₁, A, d₁, a₁, r₁, m₁⟩ := radical_exists T D P Q
  obtain ⟨R₂, B, d₂, a₂, r₂, m₂⟩ := radical_exists T.flip P D Q
  obtain ⟨R₃, C, d₃, a₃, r₃, m₃⟩ := radical_exists (third T) Q D P
  have r₂' : Van T D R₂ Q := fun u hu y hy z hz => r₂ y hy u hu z hz
  have m₂' : ∀ y ∈ P, (∀ u ∈ D, ∀ z ∈ Q, T u y z = 0) → y ∈ R₂ :=
    fun y hy h0 => m₂ y hy fun u hu z hz => h0 u hu z hz
  have r₃' : Van T D P R₃ := fun u hu y hy z hz => r₃ z hz u hu y hy
  have m₃' : ∀ z ∈ Q, (∀ u ∈ D, ∀ y ∈ P, T u y z = 0) → z ∈ R₃ :=
    fun z hz h0 => m₃ z hz fun u hu y hy => h0 u hu y hy
  obtain ⟨hfwd, hlift⟩ :=
    binary g₁ s₁ g₂ s₂ g₃ s₃ d₁ a₁ r₁ m₁ d₂ a₂ r₂' m₂' d₃ a₃ r₃' m₃'
  obtain ⟨hpaid, hA, hB, hC, hroute⟩ := hfwd h
  exact ⟨D, P, Q, A, B, C, le_sup_right.trans d₁.le, le_sup_right.trans d₂.le,
    le_sup_right.trans d₃.le, hpaid, hA, hB, hC, hroute, hlift hpaid _ _ _ _ hroute⟩

end

end BinaryTensorFPT.QuotientRoute

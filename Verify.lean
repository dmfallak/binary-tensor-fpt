import BinaryTensorFPT

/-! # Referee Verification Script — BinaryTensorFPT

Type-checks all headline Lean 4 theorems for deterministic FPT binary 3-tensor
slice-rank extraction, exact geometric-rank nested-cube helpers, and the
elementary GIT-free proof of `GR(T) <= SR_{F2}(T) <= floor(5/2 * GR(T))`.
Exhibits a concrete non-degenerate binary 3-tensor witness (`unitForm2`) ruling
out vacuous hypotheses, and runs `#print axioms` on every audited declaration.
-/

namespace BinaryTensorFPTAudit

open Module BinaryTensorFPT BinaryTensorFPT.BinaryBox

/-! ## 1. Headline declarations -/

section HeadlineChecks

-- Main Theorem 1: Deterministic FPT active quotient + binary direction search (1/12 ridge)
#check @RankQuotient.preserve
#check @RankQuotient.retained_generated
#check @RankQuotient.dimension
#check @RankQuotient.child
#check @RankQuotient.restore
#check @BinaryBox.curve_bias
#check @BinaryBox.translated_hit
#check @BinaryBox.useful
#check @ShiftRoutes.bias
#check @ShiftRoutes.size
#check @ShiftRoutes.source
#check @ShiftRoutes.short
#check @ShiftRoutes.complete
#check @ShiftRoutes.sound
#check @ShiftRoutes.binary
#check @QuotientRoute.splitting_exists
#check @QuotientRoute.radical_exists
#check @QuotientRoute.binary
#check @QuotientRoute.binary_exists
#check @QuotientRoute.direction_card_bound

-- Randomized 2^(-9b) companion, independent repetition, and contraction-profile lower bound
#check @BinaryBox.rank_pair
#check @BinaryBox.rectangle
#check @BinaryBox.many
#check @BinaryBox.profile
#check @BinaryBox.chance
#check @BinaryBox.success
#check @BinaryBox.sound
#check @TrialBounds.ordinary_le
#check @TrialBounds.amplify
#check @TrialBounds.ordinary_miss

-- Main Theorem 2: Exact geometric rank via nested cubes (Vandermonde & trace helpers)
#check @Cubes.hits
#check @Cubes.avoid
#check @Cubes.choose
#check @Cubes.three
#check @Cubes.trace_witness
#check @Cubes.separator
#check @Cubes.loss
#check @Cubes.array_size
#check @Cubes.log_bound

-- Supporting Theorem 3: Elementary GIT-free GR <= SR_{F2} <= floor(5/2 * GR)
#check @Geometric.differentiate
#check @Geometric.tangent
#check @Adapted.simultaneous
#check @Adapted.fixed_pivot
#check @Adapted.descent
#check @Descent.minimum
#check @Descent.unique
#check @Descent.common_minimum
#check @BoxDescent.binary_box
#check @Tuple.dimension
#check @Tuple.tangent_box
#check @Tuple.attainment
#check @Tuple.comparison
#check @Asymmetric.comparison

end HeadlineChecks

/-! ## 2. Non-degenerate finite witness: 2x2x2 unit tensor x₀ y₀ z₀ + x₁ y₁ z₁ -/

section Witness

abbrev W2 := Fin 2 → F2

def unitTable2 : Descent.Tables 2 2 2 :=
  fun i j k => if i = j ∧ j = k then 1 else 0

noncomputable def unitForm2 : Form W2 W2 W2 where
  toFun x :=
    { toFun := fun y =>
        { toFun := fun z => x 0 * y 0 * z 0 + x 1 * y 1 * z 1
          map_add' := fun z₁ z₂ => by simp; ring
          map_smul' := fun c z => by simp; ring }
      map_add' := fun y₁ y₂ => by ext z; simp; ring
      map_smul' := fun c y => by ext z; simp; ring }
  map_add' := fun x₁ x₂ => by ext y z; simp; ring
  map_smul' := fun c x => by ext y z; simp; ring

theorem unitForm2_eval (x y z : W2) :
    unitForm2 x y z = Geometric.trilinear unitTable2 x y z := by
  simp [unitForm2, Geometric.trilinear, unitTable2, Fin.sum_univ_two]

theorem unitForm2_feasible_two : Feasible unitForm2 ⊤ ⊤ ⊤ 2 := by
  refine ⟨⊥, bot_le, ⊤, le_rfl, ⊤, le_rfl, ?_, ?_⟩
  · intro x hx y _ z _
    have hx0 : x = 0 := by simpa using hx
    rw [hx0]
    simp [unitForm2]
  · simp [price]

theorem unitForm2_not_feasible_one : ¬ Feasible unitForm2 ⊤ ⊤ ⊤ 1 := by
  rintro ⟨X, _, Y, _, Z, _, van, cost⟩
  rw [price_top, price_top, price_top] at cost
  have hcard : ∀ (U : Plane W2), finrank F2 U + codim U = 2 := fun U => by
    have h := U.finrank_quotient_add_finrank
    rw [Module.finrank_fin_fun] at h
    unfold codim
    omega
  have hx : 1 ≤ finrank F2 X := by have := hcard X; omega
  have hy : 1 ≤ finrank F2 Y := by have := hcard Y; omega
  have hz : 1 ≤ finrank F2 Z := by have := hcard Z; omega
  have hpos : ∀ (U : Plane W2), 1 ≤ finrank F2 U → ∃ v ∈ U, v ≠ 0 := fun U hU =>
    Submodule.exists_mem_ne_zero_of_ne_bot (fun hbot => by rw [hbot, finrank_bot] at hU; omega)
  have htop : ∀ (U : Plane W2), codim U = 0 → U = ⊤ := fun U hU => by
    have := hcard U
    exact Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega)
  by_cases hcX : codim X = 0
  · have hXt := htop X hcX
    by_cases hcY : codim Y = 0
    · have hYt := htop Y hcY
      obtain ⟨z, hzZ, hzne⟩ := hpos Z hz
      by_cases hz0 : z 0 = 1
      · have h0 := van (Pi.single 0 1) (by rw [hXt]; trivial) (Pi.single 0 1) (by rw [hYt]; trivial) z hzZ
        simp [unitForm2, hz0] at h0
      · have hz0' : z 0 = 0 := (f2_eq_zero_or_one (z 0)).resolve_right hz0
        have hz1 : z 1 = 1 := by
          rcases f2_eq_zero_or_one (z 1) with h1 | h1
          · exfalso; apply hzne; funext i; fin_cases i <;> assumption
          · exact h1
        have h1 := van (Pi.single 1 1) (by rw [hXt]; trivial) (Pi.single 1 1) (by rw [hYt]; trivial) z hzZ
        simp [unitForm2, hz1] at h1
    · have hZt := htop Z (by omega)
      obtain ⟨y, hyY, hyne⟩ := hpos Y hy
      by_cases hy0 : y 0 = 1
      · have h0 := van (Pi.single 0 1) (by rw [hXt]; trivial) y hyY (Pi.single 0 1) (by rw [hZt]; trivial)
        simp [unitForm2, hy0] at h0
      · have hy0' : y 0 = 0 := (f2_eq_zero_or_one (y 0)).resolve_right hy0
        have hy1 : y 1 = 1 := by
          rcases f2_eq_zero_or_one (y 1) with h1 | h1
          · exfalso; apply hyne; funext i; fin_cases i <;> assumption
          · exact h1
        have h1 := van (Pi.single 1 1) (by rw [hXt]; trivial) y hyY (Pi.single 1 1) (by rw [hZt]; trivial)
        simp [unitForm2, hy1] at h1
  · have hYt := htop Y (by omega)
    have hZt := htop Z (by omega)
    obtain ⟨x, hxX, hxne⟩ := hpos X hx
    by_cases hx0 : x 0 = 1
    · have h0 := van x hxX (Pi.single 0 1) (by rw [hYt]; trivial) (Pi.single 0 1) (by rw [hZt]; trivial)
      simp [unitForm2, hx0] at h0
    · have hx0' : x 0 = 0 := (f2_eq_zero_or_one (x 0)).resolve_right hx0
      have hx1 : x 1 = 1 := by
        rcases f2_eq_zero_or_one (x 1) with h1 | h1
        · exfalso; apply hxne; funext i; fin_cases i <;> assumption
        · exact h1
      have h1 := van x hxX (Pi.single 1 1) (by rw [hYt]; trivial) (Pi.single 1 1) (by rw [hZt]; trivial)
      simp [unitForm2, hx1] at h1

theorem unitForm2_quotient_route_witness :
    ∃ (D P Q A B C : Plane W2),
      A ≤ D ∧ B ≤ P ∧ C ≤ Q ∧
      codim D + codim P + codim Q ≤ 2 ∧
      finrank F2 A ≤ RankQuotient.limit 2 ∧
      finrank F2 B ≤ RankQuotient.limit 2 ∧
      finrank F2 C ≤ RankQuotient.limit 2 ∧
      ShiftRoutes.route unitForm2 (ShiftRoutes.directions 3) (ShiftRoutes.directions 3)
        (ShiftRoutes.directions 3) (2 - (codim D + codim P + codim Q))
        (2 - (codim D + codim P + codim Q)) A B C ∧
      Feasible unitForm2 ⊤ ⊤ ⊤ (2 * 2) :=
  QuotientRoute.binary_exists unitForm2_feasible_two

theorem unitTable2_asymmetric_witness :
    SliceRankBounds (Geometric.trilinear (K := F2) unitTable2)
      (Tuple.rank unitTable2) (5 * Tuple.rank unitTable2 / 2) :=
  Asymmetric.comparison unitTable2

end Witness

/-! ## 3. Live Axiom Audit -/

#print axioms BinaryTensorFPT.RankQuotient.preserve
#print axioms BinaryTensorFPT.RankQuotient.retained_generated
#print axioms BinaryTensorFPT.RankQuotient.dimension
#print axioms BinaryTensorFPT.RankQuotient.child
#print axioms BinaryTensorFPT.RankQuotient.restore
#print axioms BinaryTensorFPT.BinaryBox.curve_bias
#print axioms BinaryTensorFPT.BinaryBox.translated_hit
#print axioms BinaryTensorFPT.BinaryBox.useful
#print axioms BinaryTensorFPT.ShiftRoutes.bias
#print axioms BinaryTensorFPT.ShiftRoutes.size
#print axioms BinaryTensorFPT.ShiftRoutes.source
#print axioms BinaryTensorFPT.ShiftRoutes.short
#print axioms BinaryTensorFPT.ShiftRoutes.complete
#print axioms BinaryTensorFPT.ShiftRoutes.sound
#print axioms BinaryTensorFPT.ShiftRoutes.binary
#print axioms BinaryTensorFPT.QuotientRoute.splitting_exists
#print axioms BinaryTensorFPT.QuotientRoute.radical_exists
#print axioms BinaryTensorFPT.QuotientRoute.binary
#print axioms BinaryTensorFPT.QuotientRoute.binary_exists
#print axioms BinaryTensorFPT.QuotientRoute.direction_card_bound
#print axioms BinaryTensorFPT.BinaryBox.rank_pair
#print axioms BinaryTensorFPT.BinaryBox.rectangle
#print axioms BinaryTensorFPT.BinaryBox.many
#print axioms BinaryTensorFPT.BinaryBox.profile
#print axioms BinaryTensorFPT.BinaryBox.chance
#print axioms BinaryTensorFPT.BinaryBox.success
#print axioms BinaryTensorFPT.BinaryBox.sound
#print axioms BinaryTensorFPT.TrialBounds.ordinary_le
#print axioms BinaryTensorFPT.TrialBounds.amplify
#print axioms BinaryTensorFPT.TrialBounds.ordinary_miss
#print axioms BinaryTensorFPT.Cubes.hits
#print axioms BinaryTensorFPT.Cubes.avoid
#print axioms BinaryTensorFPT.Cubes.choose
#print axioms BinaryTensorFPT.Cubes.three
#print axioms BinaryTensorFPT.Cubes.trace_witness
#print axioms BinaryTensorFPT.Cubes.separator
#print axioms BinaryTensorFPT.Cubes.loss
#print axioms BinaryTensorFPT.Cubes.array_size
#print axioms BinaryTensorFPT.Cubes.log_bound
#print axioms BinaryTensorFPT.Geometric.differentiate
#print axioms BinaryTensorFPT.Geometric.tangent
#print axioms BinaryTensorFPT.Adapted.simultaneous
#print axioms BinaryTensorFPT.Adapted.fixed_pivot
#print axioms BinaryTensorFPT.Adapted.descent
#print axioms BinaryTensorFPT.Descent.minimum
#print axioms BinaryTensorFPT.Descent.unique
#print axioms BinaryTensorFPT.Descent.common_minimum
#print axioms BinaryTensorFPT.BoxDescent.binary_box
#print axioms BinaryTensorFPT.Tuple.dimension
#print axioms BinaryTensorFPT.Tuple.tangent_box
#print axioms BinaryTensorFPT.Tuple.attainment
#print axioms BinaryTensorFPT.Tuple.comparison
#print axioms BinaryTensorFPT.Asymmetric.comparison
#print axioms BinaryTensorFPTAudit.unitForm2_feasible_two
#print axioms BinaryTensorFPTAudit.unitForm2_not_feasible_one
#print axioms BinaryTensorFPTAudit.unitForm2_quotient_route_witness
#print axioms BinaryTensorFPTAudit.unitTable2_asymmetric_witness

end BinaryTensorFPTAudit

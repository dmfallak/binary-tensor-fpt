import BinaryTensorFPT.Tuple

namespace BinaryTensorFPT.Tuple

open Module Geometric Descent Adapted BoxDescent

noncomputable section

variable {l m n : ℕ} {K : Type} [Field K] [Algebra F2 K]

omit [Algebra F2 K] in
theorem rank_on_rectangle (M : (Fin m → K) →ₗ[K] Dual K (Fin n → K))
    (Y : Space K m) (Z : Space K n) (h : ∀ y ∈ Y, ∀ z ∈ Z, M y z = 0) :
    finrank K M.range ≤ cost Y + cost Z := by
  let N := M.comp Y.subtype
  have e : N.range ≤ Z.dualAnnihilator := by
    rintro _ ⟨y,rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr (h y y.property)
  let A : N.ker →ₗ[K] M.ker :=
    (Y.subtype.comp N.ker.subtype).codRestrict M.ker (fun v => v.property)
  have ai : Function.Injective A := by
    intro u v eq
    exact Subtype.ext (Subtype.ext (congrArg (fun z : M.ker => z.val) eq))
  have a := LinearMap.finrank_le_finrank_of_injective ai
  have b := Submodule.finrank_mono e
  have c := Subspace.finrank_add_finrank_dualAnnihilator_eq Z
  have f := M.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at c f
  have i := N.finrank_range_add_finrank_ker
  have j := complement Y
  have k := complement Z
  omega

theorem axes_in (X : Space F2 l) :
    ∃ (b : Axes F2 l) (s : Finset (Fin l)), (∀ i ∈ s, b i ∈ X) ∧ l ≤ s.card + cost X := by
  classical
  obtain ⟨b,p,h,u,v⟩ := frame X
  let s := Finset.univ.filter fun i => b i ∈ X
  refine ⟨b,s,fun _ hi => (Finset.mem_filter.mp hi).2,?_⟩
  have z : ∑ i, (if b i ∈ X then (1:ℝ) else 0) + ∑ i, p i ≥ (l:ℝ) := by
    rw [← Finset.sum_add_distrib]
    have a (i : Fin l) (_ : i ∈ Finset.univ) :
        1 ≤ (if b i ∈ X then (1:ℝ) else 0) + p i := by
      by_cases hi : b i ∈ X
      · simpa [hi] using (show 0 ≤ p i from h.1 i)
      · simp [hi,(u i).resolve_left hi]
    simpa using Finset.sum_le_sum a
  rw [Finset.sum_boole] at z
  exact_mod_cast (show (l:ℝ) ≤ (s.card:ℝ) + cost X from
    z.trans (add_le_add le_rfl v))

def extended (K : Type) [Field K] [Algebra F2 K] (X : Space F2 l) : Space K l :=
  Submodule.span K (extend K '' (X : Set (Fin l → F2)))

theorem extension_cost (X : Space F2 l) : cost (extended K X) ≤ cost X := by
  obtain ⟨b,s,u,v⟩ := axes_in X
  obtain ⟨c,e⟩ := lift_basis b K
  let a : s → Fin l → K := fun i => c i.val
  have li : LinearIndependent K a := c.linearIndependent.comp _ Subtype.val_injective
  have le : Submodule.span K (Set.range a) ≤ extended K X := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.subset_span ⟨_,u _ i.property,e i.val⟩
  have h := Submodule.finrank_mono le
  rw [finrank_span_eq_card li,Fintype.card_coe] at h
  have r := complement (extended K X)
  omega

theorem in_span {P : (Fin l → K) → Prop} {X : Space F2 l} {x : Fin l → K}
    (base : ∀ y ∈ X, P (extend K y)) (zero : P 0)
    (add : ∀ a b, P a → P b → P (a+b)) (smul : ∀ (c : K) a, P a → P (c • a))
    (hx : x ∈ extended K X) : P x := by
  refine Submodule.span_induction (p := fun v _ => P v) ?_ zero
    (fun a b _ _ => add a b) (fun c a _ => smul c a) hx
  rintro _ ⟨a,ha,rfl⟩
  exact base a ha

theorem extension_box {T : Tables l m n} {X : Space F2 l} {Y : Space F2 m} {Z : Space F2 n}
    (h : Box T X Y Z) : Box T (extended K X) (extended K Y) (extended K Z) := by
  intro x hx y hy z hz
  change form T x y z = 0
  refine in_span (P := fun a => form T a y z = 0) ?_ (by simp)
    (by intros; simp_all) (by intros; simp_all) hx
  intro a ha
  refine in_span (P := fun b => form T (extend K a) b z = 0) ?_ (by simp)
    (by intros; simp_all) (by intros; simp_all) hy
  intro b hb
  refine in_span (P := fun c => form T (extend K a) (extend K b) c = 0) ?_ (by simp)
    (by intros; simp_all) (by intros; simp_all) hz
  intro c hc
  change trilinear T _ _ _ = 0
  rw [extend_eval,h _ ha _ hb _ hc,map_zero]

abbrev Rational (ι : Type) := FractionRing (MvPolynomial ι F2)

def parameter {ι : Type} (i : ι) : Rational ι :=
  algebraMap (MvPolynomial ι F2) (Rational ι) (MvPolynomial.X i)

theorem parameter_dim (ι : Type) [Fintype ι] :
    (Algebra.trdeg F2 (Rational ι)).toNat = Fintype.card ι := by
  have : Algebra.IsAlgebraic (MvPolynomial ι F2) (Rational ι) :=
    IsFractionRing.comap_isAlgebraic_iff.mpr
      (inferInstance : Algebra.IsAlgebraic (Rational ι) (Rational ι))
  have ht : IsTranscendenceBasis F2 (@parameter ι) :=
    (IsTranscendenceBasis.mvPolynomial ι F2).algebraMap_comp
  rw [← ht.cardinalMk_eq_trdeg]
  simp

theorem parameter_gen {ι : Type} (L : IntermediateField F2 (Rational ι))
    (h : ∀ i, parameter i ∈ L) : L = ⊤ := by
  have all (p : MvPolynomial ι F2) : algebraMap (MvPolynomial ι F2) (Rational ι) p ∈ L := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      change algebraMap (MvPolynomial ι F2) (Rational ι) (algebraMap F2 _ a) ∈ L
      rw [← IsScalarTower.algebraMap_apply]
      exact L.algebraMap_mem a
    | add p q hp hq => rw [map_add]; exact L.add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact L.mul_mem hp (h i)
  apply top_unique
  intro x _
  obtain ⟨p,q,_,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι F2) x
  exact L.div_mem (all p) (all q)

theorem coordinates (b : Axes F2 l) (c : Axes K l) (e : ∀ i, extend K (b i) = c i)
    (v : Fin l → F2) (i : Fin l) :
    c.coord i (extend K v) = algebraMap F2 K (b.coord i v) := by
  have hv : extend K v = ∑ j, algebraMap F2 K (b.coord j v) • c j := by
    funext k
    have u := congrArg (algebraMap F2 K) (congrFun (b.sum_repr v) k)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul] at u
    simp only [← e,extend,Basis.coord_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Function.comp_apply]
    exact u.symm
  rw [hv,map_sum]
  simp [Basis.coord_apply,Finsupp.single_apply]
  rw [Algebra.smul_def,mul_one]

theorem coord_adjoin (b : Axes F2 l) (c : Axes K l) (e : ∀ i, extend K (b i) = c i)
    (x : Fin l → K) (i : Fin l) : c.coord i x ∈ IntermediateField.adjoin F2 (Set.range x) := by
  let L := IntermediateField.adjoin F2 (Set.range x)
  have exp : x = ∑ j, x j • std K l j := by
    simpa only [← Basis.coord_apply,standard] using ((std K l).sum_repr x).symm
  have unit (j : Fin l) : std K l j = extend K (std F2 l j) := by
    funext z
    simp [std,extend,Pi.single_apply]
  change c.coord i x ∈ L
  rw [exp,map_sum]
  apply L.sum_mem
  intro j _
  rw [map_smul,smul_eq_mul,unit,coordinates b c e]
  exact L.mul_mem (IntermediateField.subset_adjoin _ _ ⟨j,rfl⟩) (L.algebraMap_mem _)

theorem generic (X : Space F2 l) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F2 L) (x : Fin l → L),
      x ∈ extended L X ∧ IntermediateField.adjoin F2 (Set.range x) = ⊤ ∧
        l - (Algebra.trdeg F2 L).toNat ≤ cost X := by
  classical
  obtain ⟨b,s,inside,bound⟩ := axes_in X
  obtain ⟨c,e⟩ := lift_basis b (Rational s)
  let x := ∑ i : s, parameter i • c i.val
  refine ⟨Rational s,inferInstance,inferInstance,x,?_,?_,?_⟩
  · refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨_,inside _ i.property,e i.val⟩
  · apply parameter_gen
    intro i
    have hx : c.coord i.val x = parameter i := by
      unfold x
      rw [map_sum]
      refine (Finset.sum_eq_single i ?_ (by simp)).trans ?_
      · intro j _ ne
        have d : j.val ≠ i.val := fun hj => ne (Subtype.ext hj)
        simp [Basis.coord_apply,Ne.symm d]
      · simp [Basis.coord_apply]
    rw [← hx]
    exact coord_adjoin b c e x i.val
  · rw [parameter_dim,Fintype.card_coe]
    omega

theorem box_bound {T : Tables l m n} {X : Space F2 l} {Y : Space F2 m} {Z : Space F2 n}
    (h : Box T X Y Z) : ∃ a, Attains T a ∧ a ≤ cost X + cost Y + cost Z := by
  obtain ⟨L,_,_,x,hx,gen,b⟩ := generic X
  have r : contraction T x ≤ cost (extended L Y) + cost (extended L Z) :=
    rank_on_rectangle (form T x) _ _ (extension_box h _ hx)
  have y := extension_cost (K := L) Y
  have z := extension_cost (K := L) Z
  refine ⟨_,⟨L,_,_,x,gen,rfl⟩,?_⟩
  unfold score
  omega

theorem attainment (T : Tables l m n) : Attains T (rank T) := by
  have h : Box T (⊥ : Space F2 l) ⊤ ⊤ := by
    intro x hx y _ z _
    rw [Submodule.mem_bot] at hx
    subst x
    change form T 0 y z = 0
    simp
  obtain ⟨a,h₁,_⟩ := box_bound h
  exact Nat.sInf_mem (s := {i | Attains T i}) ⟨a,h₁⟩

theorem comparison (T : Tables l m n) :
    SliceRankBounds (trilinear (K := F2) T) (rank T) (3*rank T) := by
  constructor
  · intro X Y Z h
    obtain ⟨a,ha,b⟩ := box_bound (T := T) (X := X) (Y := Y) (Z := Z) h
    exact (Nat.sInf_le (s := {i | Attains T i}) ha).trans b
  · obtain ⟨U,V,W,h,b⟩ := upper (attainment T)
    exact ⟨U,V,W,b,h⟩

end
end BinaryTensorFPT.Tuple

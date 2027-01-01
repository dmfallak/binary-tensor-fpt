import BinaryTensorFPT.Geometric
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace BinaryTensorFPT.Adapted

open Module Submodule

noncomputable section

variable {n : ℕ} {K : Type} [Field K]

abbrev Axes (K : Type) [Field K] (n : ℕ) := Basis (Fin n) K (Fin n → K)
abbrev Weight (n : ℕ) := Fin n → ℝ

def plane (b : Axes K n) (p : Weight n) (R : ℝ → Prop) :=
  span K (b '' {i | R (p i)})

def Lower (R : ℝ → Prop) := ∀ {x y : ℝ}, x ≤ y → R y → R x

def Same (b : Axes K n) (p : Weight n) (c : Axes K n) (q : Weight n) :=
  ∀ R, Lower R → plane b p R = plane c q R

def Holds (b : Axes K n) (p : Weight n) (c : Axes K n) (q : Weight n) :=
  ∀ i j, b.coord j (c i) ≠ 0 → p j ≤ q i

variable {b c : Axes K n} {p q : Weight n}

theorem membership {x : Fin n → K} {R : ℝ → Prop} :
    x ∈ plane b p R ↔ ∀ j, b.coord j x ≠ 0 → R (p j) := by
  rw [plane, Basis.mem_span_image]
  simp [Set.subset_def, Basis.coord_apply]

theorem contains (b : Axes K n) (p : Weight n) {R : ℝ → Prop} {i : Fin n}
    (h : R (p i)) : b i ∈ plane b p R :=
  subset_span ⟨i,h,rfl⟩

theorem dimension (b : Axes K n) (p : Weight n) (R : ℝ → Prop) [DecidablePred R] :
    finrank K (plane b p R) = (Finset.univ.filter fun i => R (p i)).card := by
  classical
  rw [plane, Set.image_eq_range]
  have hi : LinearIndependent K (fun i : {j | R (p j)} => b i.val) :=
    b.linearIndependent.comp (fun i : {j : Fin n // R (p j)} => i.val) Subtype.val_injective
  rw [finrank_span_eq_card hi]
  exact Fintype.card_subtype (fun i => R (p i))

theorem Same.holds (h : Same b p c q) : Holds b p c q := by
  intro i j hj
  have hi : c i ∈ plane c q (· ≤ q i) := contains _ _ le_rfl
  rw [← h _ (fun h1 h2 => le_trans h1 h2)] at hi
  exact membership.mp hi j hj

theorem Holds.incl (h : Holds b p c q) (R : ℝ → Prop) (hr : Lower R) :
    plane c q R ≤ plane b p R := by
  refine span_le.mpr ?_
  rintro _ ⟨i,hi,rfl⟩
  exact membership.mpr fun j hj => hr (h i j hj) hi

theorem Holds.same (h : Holds b p c p) : Same b p c p := by
  classical
  intro R hr
  exact (eq_of_le_of_finrank_eq (h.incl R hr) (by rw [dimension, dimension])).symm

theorem Same.count (h : Same b p c q) (t : ℝ) :
    (Finset.univ.filter fun i => p i = t).card = (Finset.univ.filter fun i => q i = t).card := by
  have card (R : ℝ → Prop) [DecidablePred R] (hr : Lower R) :
      (Finset.univ.filter fun i => R (p i)).card = (Finset.univ.filter fun i => R (q i)).card := by
    rw [← dimension b p R, ← dimension c q R, h _ hr]
  have split (v : Weight n) :
      (Finset.univ.filter fun i => v i < t).card + (Finset.univ.filter fun i => v i = t).card =
         (Finset.univ.filter fun i => v i ≤ t).card := by
    have a := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun i => v i ≤ t) (fun i => v i < t)
    simpa only [Finset.filter_filter, and_iff_right_of_imp (fun h => le_of_lt h),
      not_lt, le_antisymm_iff.symm] using a
  have e := card (· ≤ t) (fun h1 h2 => le_trans h1 h2)
  have f := card (· < t) (fun h1 h2 => lt_of_le_of_lt h1 h2)
  have a := split p
  have z := split q
  omega

theorem Same.sum (h : Same b p c q) (f : ℝ → ℝ) :
    (∑ i, f (p i)) = ∑ i, f (q i) := by
  classical
  let S := Finset.univ.image p ∪ Finset.univ.image q
  have conv (u : Weight n) (hu : ∀ i ∈ Finset.univ, u i ∈ S) :
      (∑ i, f (u i)) = ∑ t ∈ S, (Finset.univ.filter fun i => u i = t).card • f t := by
    rw [← Finset.sum_fiberwise_of_maps_to hu (fun i => f (u i))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl fun i hi => congrArg f (Finset.mem_filter.mp hi).2
  rw [conv p (by intros; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp))),
    conv q (by intros; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simp)))]
  exact Finset.sum_congr rfl fun t _ => by rw [h.count]

def order (p : Weight n) (i : Fin n) := toLex (p i, i)

theorem unique (p : Weight n) : Function.Injective (order p) := by
  intro i j h
  exact congrArg Prod.snd (toLex.injective h)

def Leads (b : Axes K n) (p : Weight n) (x : Fin n → K) (i : Fin n) :=
  b.coord i x ≠ 0 ∧ ∀ j, b.coord j x ≠ 0 → order p j ≤ order p i

theorem nz {x : Fin n → K} (b : Axes K n) (hx : x ≠ 0) :
    ∃ i, b.coord i x ≠ 0 := by
  by_contra! h
  apply hx
  apply b.repr.injective
  ext i
  simpa [Basis.coord_apply] using h i

theorem lead {x : Fin n → K} (b : Axes K n) (p : Weight n) (hx : x ≠ 0) :
    ∃ i, Leads b p x i := by
  classical
  let s := Finset.univ.filter fun i => b.coord i x ≠ 0
  obtain ⟨j,hj⟩ := nz b hx
  obtain ⟨i,hi,top⟩ := Finset.exists_max_image s (order p)
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  exact ⟨i,(Finset.mem_filter.mp hi).2,fun k h => top _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩

theorem triangular {w : Fin n → Fin n → K} (h : ∀ i, Leads b p (w i) i) :
    LinearIndependent K w := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g van i
  by_contra hi
  let s := Finset.univ.filter fun j => g j ≠ 0
  obtain ⟨r,hr,top⟩ := Finset.exists_max_image s (order p)
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have e := congrArg (b.coord r) van
  rw [map_sum,map_zero,Finset.sum_eq_single r] at e
  · rw [map_smul,smul_eq_mul] at e
    exact mul_ne_zero (Finset.mem_filter.mp hr).2 (h r).1 e
  · intro j hj ne
    rw [map_smul,smul_eq_mul]
    by_cases z : g j = 0
    · rw [z,zero_mul]
    suffices b.coord r (w j) = 0 by rw [this,mul_zero]
    by_contra hz
    exact ne (unique p (le_antisymm (top _ (Finset.mem_filter.mpr ⟨hj,z⟩)) ((h j).2 r hz)))
  · simp

theorem pivot_bound (b : Axes K n) (p : Weight n) (U : Submodule K (Fin n → K))
    (P : Fin n → Prop) [DecidablePred P]
    (mark : ∀ x ∈ U, ∀ i, Leads b p x i → P i) :
    finrank K U ≤ (Finset.univ.filter P).card := by
  let A : U →ₗ[K] ({i // P i} → K) := LinearMap.pi fun i => (b.coord i.val).comp U.subtype
  have h : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    refine eq_bot_iff.mpr ?_
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    apply Subtype.ext
    change x.val = 0
    by_contra z
    obtain ⟨i,hi⟩ := lead b p z
    exact hi.1 (congrFun hx (⟨i, mark _ x.property _ hi⟩ : {i // P i}))
  simpa [Module.finrank_pi, Fintype.card_subtype] using LinearMap.finrank_le_finrank_of_injective h

theorem axis (b : Axes K n) (p : Weight n) (i : Fin n) : Leads b p (b i) i := by
  constructor
  · simp [Basis.coord_apply]
  intro j h
  by_cases e : i = j
  · rw [e]
  simp [Basis.coord_apply, e] at h

/-- The second weight of a pivot is the first level where that pivot occurs. -/
theorem minimum (b c : Axes K n) (p q : Weight n) (i : Fin n) :
    ∃ t, (∃ x ∈ plane c q (· ≤ t), Leads b p x i) ∧
      ∀ R, Lower R → ∀ x ∈ plane c q R, Leads b p x i → R t := by
  classical
  have find (R : ℝ → Prop) (x : Fin n → K) (hx : x ∈ plane c q R)
      (e : Leads b p x i) : ∃ j, R (q j) ∧ x ∈ plane c q (· ≤ q j) := by
    have z : x ≠ 0 := fun he => e.1 (by rw [he, map_zero])
    obtain ⟨l,hl⟩ := nz c z
    let s := Finset.univ.filter fun j => c.coord j x ≠ 0
    obtain ⟨j,hj,top⟩ := Finset.exists_max_image s q
      ⟨l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩⟩
    exact ⟨j,membership.mp hx _ (Finset.mem_filter.mp hj).2,
      membership.mpr fun k hk => top k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)⟩
  let D := Finset.univ.filter fun j => ∃ x ∈ plane c q (· ≤ q j), Leads b p x i
  obtain ⟨j,-,hj⟩ := find (fun _ => True) (b i)
    (membership.mpr fun _ _ => trivial) (axis b p i)
  obtain ⟨k,hk,least⟩ := Finset.exists_min_image D q
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,_,hj,axis b p i⟩⟩
  refine ⟨q k, (Finset.mem_filter.mp hk).2, ?_⟩
  intro R hr x hx e
  obtain ⟨l,hl,h⟩ := find R _ hx e
  exact hr (least l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,h,e⟩)) hl

/-- Additional conditions may be imposed independently on each pivot. -/
theorem adapted (b c : Axes K n) (p q : Weight n) (C : (Fin n → K) → Prop)
    (sel : ∀ i t, (∃ x ∈ plane c q (· ≤ t), Leads b p x i) →
        ∃ x ∈ plane c q (· ≤ t), Leads b p x i ∧ C x) :
    ∃ (u : Axes K n) (r : Weight n), Same b p u p ∧ Same c q u r ∧
      (∀ i, C (u i)) ∧ ∀ i, ∃ j, r i = q j := by
  classical
  choose r existsPivot least using minimum b c p q
  choose w hw orderW fixW using fun i => sel i (r i) (existsPivot i)
  have li := triangular orderW
  have top : span K (Set.range w) = ⊤ := eq_of_le_of_finrank_eq le_top
    (by rw [finrank_span_eq_card li, finrank_top, Module.finrank_pi])
  let u := Basis.mk li top.ge
  have uw (i : Fin n) : u i = w i := by simp [u]
  have first : Holds b p u p := by
    intro i j h
    rw [uw] at h
    exact Prod.Lex.monotone_fst _ _ ((orderW i).2 j h)
  have second : Holds c q u r := by
    intro i j h
    rw [uw] at h
    exact membership.mp (hw i) j h
  have both : Same c q u r := by
    intro R hr
    refine (eq_of_le_of_finrank_le (second.incl R hr) ?_).symm
    rw [dimension u]
    exact pivot_bound b p _ (fun i => R (r i)) (fun x hx i => least i R hr x hx)
  refine ⟨u,r,first.same,both,fun i => (uw i).symm ▸ fixW i, ?_⟩
  intro i
  by_contra! no
  have h := both.count (r i)
  have z : (Finset.univ.filter fun j => q j = r i) = ∅ := by
    ext j
    simp [Ne.symm (no j)]
  have ne : (Finset.univ.filter fun j => r j = r i).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [z,Finset.card_empty] at h
  exact (Finset.card_pos.mpr ne).ne' h.symm

theorem simultaneous (b c : Axes K n) (p q : Weight n) :
    ∃ (u : Axes K n) (r : Weight n), Same b p u p ∧ Same c q u r ∧
      ∀ i, ∃ j, r i = q j := by
  obtain ⟨u,r,x,y,-,h⟩ := adapted b c p q (fun _ => True) (by simp)
  exact ⟨u,r,x,y,h⟩

section Descent

def sq (x : Fin n → K) (i : Fin n) := x i ^ 2

def std (K : Type) [Field K] (n : ℕ) : Axes K n := Pi.basisFun _ _

theorem standard (x : Fin n → K) (i : Fin n) : (std K n).coord i x = x i := by
  simp [std, Basis.coord_apply]

/-- In a plane stable under squaring, a normalized pivot of minimal
support has every entry fixed by squaring. -/
theorem fixed_pivot {U : Submodule K (Fin n → K)}
    (stable : ∀ x ∈ U, sq x ∈ U) (p : Weight n) (i : Fin n)
    (existsPivot : ∃ x ∈ U, Leads (std K n) p x i) :
    ∃ x ∈ U, Leads (std K n) p x i ∧ sq x = x := by
  classical
  let size (x : Fin n → K) := (Finset.univ.filter fun j => x j ≠ 0).card
  let P (m : ℕ) := ∃ x ∈ U, x i = 1 ∧ (∀ j, x j ≠ 0 → order p j ≤ order p i) ∧ size x = m
  have ex : ∃ m, P m := by
    obtain ⟨x,hx,top⟩ := existsPivot
    simp only [Leads,standard] at top
    refine ⟨_,(x i)⁻¹ • x,U.smul_mem _ hx,by simp [top.1],?_,rfl⟩
    intro j hj
    exact top.2 j fun k => hj (by simp [k])
  obtain ⟨x,hx,hi,leadX,eq⟩ := Nat.find_spec ex
  refine ⟨x,hx,by simp only [Leads,standard,hi,one_ne_zero,ne_eq,not_false_eq_true,true_and]; exact leadX,?_⟩
  by_contra ne
  let y := sq x - x
  have hy : y ∈ U := U.sub_mem (stable _ hx) hx
  have yi : y i = 0 := by simp [y,sq,hi]
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! no
    exact ne (sub_eq_zero.mp (funext no))
  let z := x - (x j / y j) • y
  have hz : z ∈ U := U.sub_mem hx (U.smul_mem _ hy)
  have keep (k : Fin n) (h : x k = 0) : y k = 0 := by simp [y,sq,h]
  have sub (k : Fin n) (h : z k ≠ 0) : x k ≠ 0 := fun k' => h (by simp [z,k',keep _ k'])
  have minimal : Nat.find ex ≤ size z :=
    Nat.find_min' ex ⟨z,hz,by simp [z,yi,hi],fun k h => leadX k (sub k h),rfl⟩
  have e : size z < size x := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).mpr ⟨j,?_,?_⟩)
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,sub k (Finset.mem_filter.mp hk).2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hj (keep j h)⟩
    · simp [z,div_mul_cancel₀ _ hj]
  exact (not_lt_of_ge (eq.le.trans minimal)) e

variable [Algebra F2 K]

theorem squared_combination (b : Axes K n) (x : Fin n → K) :
    sq x = ∑ i, ((b.repr x) i ^ 2) • sq (b i) := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap F2 K).injective 2
  ext j
  have h := congrArg (frobenius K 2) (congrFun (b.sum_repr x) j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, frobenius_def] at h
  simpa only [sq, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h.symm

theorem squared_basis (b : Axes K n) :
    ∃ b' : Axes K n, ∀ i, b' i = sq (b i) := by
  let w := fun i => sq (b i)
  have top : ⊤ ≤ span K (Set.range w) := by
    rw [← (std K n).span_eq]
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    have e : sq (std K n i) = std K n i := by
      ext j
      simp [std,sq,Pi.single_apply]
    rw [← e,squared_combination b]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (subset_span ⟨j,rfl⟩)
  have li := linearIndependent_of_top_le_span_of_card_eq_finrank top (by rw [Module.finrank_pi])
  exact ⟨Basis.mk li top,fun i => Basis.mk_apply _ _ i⟩

theorem stable {b' : Axes K n} (e : ∀ i, b' i = sq (b i)) (h : Same b p b' p)
    (t : ℝ) (x : Fin n → K) (hx : x ∈ plane b p (· ≤ t)) :
    sq x ∈ plane b p (· ≤ t) := by
  rw [h _ (fun h1 h2 => le_trans h1 h2),squared_combination b]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases z : (b.repr x) j = 0
  · simp [z]
  rw [← e]
  exact Submodule.smul_mem _ _ (contains b' p (membership.mp hx _ z))

def extend (K : Type) [Field K] [Algebra F2 K] (v : Fin n → F2) := algebraMap F2 K ∘ v

theorem binary {x : K} (hx : x^2 = x) : ∃ a : F2, algebraMap F2 K a = x := by
  have : x*(x-1) = 0 := by rw [mul_sub, mul_one, ← pow_two, hx, sub_self]
  rcases mul_eq_zero.mp this with h|h
  · exact ⟨0,by rw [map_zero,h]⟩
  · exact ⟨1,by rw [map_one, sub_eq_zero.mp h]⟩

theorem binary_basis (v : Fin n → Fin n → F2) (u : Axes K n)
    (e : ∀ i, extend K (v i) = u i) :
    ∃ w : Axes F2 n, ∀ i, extend K (w i) = u i := by
  have li : LinearIndependent F2 v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g van i
    have eq : ∑ j, algebraMap F2 K (g j) • u j = 0 := by
      ext k
      have h := congrArg (algebraMap F2 K) (congrFun van k)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,map_sum,map_mul,map_zero] at h
      simpa only [← e,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
        extend,Function.comp_apply] using h
    exact (algebraMap F2 K).injective ((Fintype.linearIndependent_iff.mp u.linearIndependent
      (fun j => algebraMap F2 K (g j)) eq i).trans (map_zero _).symm)
  have top : span F2 (Set.range v) = ⊤ := eq_of_le_of_finrank_eq le_top
    (by rw [finrank_span_eq_card li, finrank_top, Module.finrank_pi])
  exact ⟨Basis.mk li top.ge, fun i => by rw [Basis.mk_apply,e]⟩

theorem descent {b' : Axes K n} (e : ∀ i, b' i = sq (b i)) (h : Same b p b' p) :
    ∃ (w : Axes F2 n) (u : Axes K n) (r : Weight n),
      (∀ i, extend K (w i) = u i) ∧ Same b p u r ∧ ∀ i, ∃ j, r i = p j := by
  obtain ⟨u,r,-,eq,fixU,perm⟩ := adapted (std K n) b 0 p (fun x => sq x = x)
    (fun i t => fixed_pivot (stable e h t) 0 i)
  have ex (i j : Fin n) : ∃ a : F2, algebraMap F2 K a = u i j := binary (congrFun (fixU i) j)
  choose v hv using ex
  obtain ⟨w,hw⟩ := binary_basis v u (fun i => funext (hv i))
  exact ⟨w,u,r,hw,eq,perm⟩

end Descent
end
end BinaryTensorFPT.Adapted

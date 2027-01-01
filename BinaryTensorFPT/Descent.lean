import BinaryTensorFPT.Adapted
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

namespace BinaryTensorFPT.Descent

open Module Adapted Geometric

noncomputable section

abbrev Tables (l m n : ℕ) := Fin l → Fin m → Fin n → F2
abbrev Bases (K : Type) [Field K] (l m n : ℕ) := Axes K l × Axes K m × Axes K n
abbrev Prices (l m n : ℕ) := Weight l × Weight m × Weight n
abbrev Mask (l m n : ℕ) := Fin l → Fin m → Fin n → Prop

variable {l m n : ℕ} {K : Type} [Field K] [Algebra F2 K]

def support (T : Tables l m n) (B : Bases K l m n) : Mask l m n :=
  fun i j k => trilinear T (B.1 i) (B.2.1 j) (B.2.2 k) ≠ 0

def Covers (M : Mask l m n) (p : Prices l m n) :=
  p ∈ Set.Icc 0 1 ∧ ∀ i j k, M i j k → 1 ≤ p.1 i + p.2.1 j + p.2.2 k

def feasible (T : Tables l m n) (K : Type) [Field K] [Algebra F2 K] : Set (Prices l m n) :=
  {p | ∃ B : Bases K l m n, Covers (support T B) p}

def price (p : Prices l m n) : ℝ := (∑ i, p.1 i) + (∑ j, p.2.1 j) + ∑ k, p.2.2 k
def norm (p : Prices l m n) : ℝ := (∑ i, p.1 i ^ 2) + (∑ j, p.2.1 j ^ 2) + ∑ k, p.2.2 k ^ 2

def weighted (w : ℝ) (p : Prices l m n) : ℝ :=
  w * (∑ i, p.1 i) + (∑ j, p.2.1 j) + ∑ k, p.2.2 k

theorem uniform (p : Prices l m n) : weighted 1 p = price p := by
  simp [weighted, price]

variable {w : ℝ}

def Optimal (T : Tables l m n) (B : Bases K l m n) (p : Prices l m n) (w : ℝ := 1) :=
  Covers (support T B) p ∧
    ∀ q ∈ feasible T K, weighted w p ≤ weighted w q ∧ (weighted w q ≤ weighted w p → norm p ≤ norm q)

theorem compact_mask (M : Mask l m n) : IsCompact {p | Covers M p} := by
  let S (i : Fin l) (j : Fin m) (k : Fin n) := {p : Prices l m n |
      1 ≤ p.1 i + p.2.1 j + p.2.2 k}
  have e : {p | Covers M p} = Set.Icc 0 1 ∩ ⋂ i, ⋂ j, ⋂ k, ⋂ (_ : M i j k), S i j k := by
    ext p
    simp only [Covers,Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,S]
  rw [e]
  apply isCompact_Icc.inter_right
  refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
    isClosed_iInter fun _ => ?_
  exact isClosed_le continuous_const
    ((((continuous_apply i).comp continuous_fst).add
      ((continuous_apply j).comp (continuous_fst.comp continuous_snd))).add
      ((continuous_apply k).comp (continuous_snd.comp continuous_snd)))

/-- Only the subsets of the finite coefficient table enter the compactness argument. -/
theorem compact (T : Tables l m n) : IsCompact (feasible T K) := by
  let S := Set.range (fun B : Bases K l m n => support T B)
  have eq : feasible T K = ⋃ M ∈ S, {p | Covers M p} := by
    ext p
    simp [feasible,S]
  rw [eq]
  exact (Set.toFinite S).isCompact_biUnion fun M _ => compact_mask M

theorem minimum (T : Tables l m n) (K : Type) [Field K] [Algebra F2 K] (w : ℝ := 1) :
    ∃ (B : Bases K l m n) (p : Prices l m n), Optimal T B p w := by
  have h : (feasible T K).Nonempty := by
    refine ⟨1,(std K l,std K m,std K n),⟨zero_le_one,le_rfl⟩,?_⟩
    intro i j k _
    norm_num
  have cost : Continuous (weighted (l := l) (m := m) (n := n) w) := by
    unfold weighted
    fun_prop
  have sqcost : Continuous (norm (l := l) (m := m) (n := n)) := by
    unfold norm
    fun_prop
  obtain ⟨a,ha,least⟩ := (compact T (K := K)).exists_isMinOn h cost.continuousOn
  have c := (compact T (K := K)).inter_right (isClosed_le cost (continuous_const (y := weighted w a)))
  obtain ⟨p,⟨⟨B,hB⟩,hp⟩,opt⟩ := c.exists_isMinOn ⟨a,ha,(le_rfl : weighted w a ≤ weighted w a)⟩ sqcost.continuousOn
  change weighted w p ≤ weighted w a at hp
  exact ⟨B,p,hB,fun q hq => ⟨le_trans hp (least hq), fun he => opt ⟨hq,he.trans hp⟩⟩⟩

def mid (a b : Weight n) : Weight n := fun i => (a i+b i)/2
def avg (p q : Prices l m n) : Prices l m n :=
  (mid p.1 q.1,mid p.2.1 q.2.1,mid p.2.2 q.2.2)

variable {T : Tables l m n} {B C : Bases K l m n} {p q : Prices l m n}

theorem average {M : Mask l m n} (a : Covers M p) (b : Covers M q) :
    Covers M (avg p q) := by
  obtain ⟨⟨lo,hi⟩,v⟩ := a
  obtain ⟨⟨lo',hi'⟩,w⟩ := b
  simp only [Prod.le_def,Pi.le_def,Prod.fst_zero,Prod.snd_zero,Prod.fst_one,Prod.snd_one,
    Pi.zero_apply,Pi.one_apply] at lo hi lo' hi'
  constructor
  · simp only [Set.mem_Icc,Prod.le_def,Pi.le_def,Prod.fst_zero,Prod.snd_zero,Prod.fst_one,Prod.snd_one,
      Pi.zero_apply,Pi.one_apply,avg,mid]
    exact ⟨⟨fun i => by linarith [lo.1 i, lo'.1 i],fun i => by linarith [lo.2.1 i,lo'.2.1 i],
      fun i => by linarith [lo.2.2 i,lo'.2.2 i]⟩,fun i => by linarith [hi.1 i,hi'.1 i],
      fun i => by linarith [hi.2.1 i,hi'.2.1 i],fun i => by linarith [hi.2.2 i,hi'.2.2 i]⟩
  intro i j k live
  simp only [avg,mid]
  linarith [v i j k live,w i j k live]

theorem avg_weighted (w : ℝ) (p q : Prices l m n) : weighted w (avg p q) = (weighted w p+weighted w q)/2 := by
  simp only [weighted, avg, mid, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib]
  ring

theorem avg_price (p q : Prices l m n) : price (avg p q) = (price p+price q)/2 := by
  simpa only [uniform] using avg_weighted 1 p q

def distance (a b : Weight n) := ∑ i, (a i-b i)^2

theorem dist_zero {a b : Weight n} (h : distance a b ≤ 0) : a = b := by
  funext i
  have e := Finset.single_le_sum (s := Finset.univ) (f := fun i => (a i - b i)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (e.trans h) (sq_nonneg _)))

theorem parabola (a b : Weight n) :
    4 * (∑ i, mid a b i ^ 2) + distance a b = 2 * ((∑ i, a i ^ 2) + ∑ i, b i ^ 2) := by
  simp only [distance,mid,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem rigid (a : Optimal T B p w) (b : Optimal T B q w) : p = q := by
  have x := (a.2 q ⟨B,b.1⟩).1
  have y := (b.2 p ⟨B,a.1⟩).1
  have e := (a.2 (avg p q) ⟨B,average a.1 b.1⟩).2 (by rw [avg_weighted]; linarith)
  have f := (b.2 (avg p q) ⟨B,average a.1 b.1⟩).2 (by rw [avg_weighted]; linarith)
  have nonneg {r} (a b : Weight r) : 0 ≤ distance a b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h : distance p.1 q.1 + distance p.2.1 q.2.1 + distance p.2.2 q.2.2 ≤ 0 := by
    simp only [norm,avg] at e f
    linarith [parabola p.1 q.1,parabola p.2.1 q.2.1,parabola p.2.2 q.2.2]
  have h₁ := nonneg p.1 q.1
  have h₂ := nonneg p.2.1 q.2.1
  have h₃ := nonneg p.2.2 q.2.2
  exact Prod.ext (dist_zero (by linarith)) (Prod.ext (dist_zero (by linarith)) (dist_zero (by linarith)))

def Related (B : Bases K l m n) (p : Prices l m n) (C : Bases K l m n) (q : Prices l m n) :=
  Same B.1 p.1 C.1 q.1 ∧ Same B.2.1 p.2.1 C.2.1 q.2.1 ∧ Same B.2.2 p.2.2 C.2.2 q.2.2

omit [Algebra F2 K] in
theorem sums (r : Related B p C q) : weighted w p = weighted w q ∧ norm p = norm q := by
  exact ⟨congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (w * ·) (r.1.sum id)) (r.2.1.sum id)) (r.2.2.sum id),
    congrArg₂ (· + ·) (congrArg₂ (· + ·) (r.1.sum (· ^ 2)) (r.2.1.sum (· ^ 2))) (r.2.2.sum (· ^ 2))⟩

omit [Algebra F2 K] in
theorem range_basis {r s : Weight l} {a b : Axes K l} (h : Same a r b s) (i : Fin l) :
    ∃ j, s i = r j := by
  by_contra! no
  have e := h.count (s i)
  have z : (Finset.univ.filter fun j => r j = s i) = ∅ := by
    ext j
    simp [Ne.symm (no j)]
  have ne : (Finset.univ.filter fun j => s j = s i).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  rw [z,Finset.card_empty] at e
  exact (Finset.card_pos.mpr ne).ne' e.symm

omit [Algebra F2 K] in
theorem unit (r : Related B p C q) (h : p ∈ Set.Icc 0 1) : q ∈ Set.Icc 0 1 := by
  simp only [Set.mem_Icc,Prod.le_def,Pi.le_def,Prod.fst_zero,Prod.snd_zero,Prod.fst_one,Prod.snd_one,
    Pi.zero_apply,Pi.one_apply] at h ⊢
  exact ⟨⟨fun i => by obtain ⟨j,e⟩ := range_basis r.1 i; rw [e]; exact h.1.1 j,
          fun i => by obtain ⟨j,e⟩ := range_basis r.2.1 i; rw [e]; exact h.1.2.1 j,
          fun i => by obtain ⟨j,e⟩ := range_basis r.2.2 i; rw [e]; exact h.1.2.2 j⟩,
        fun i => by obtain ⟨j,e⟩ := range_basis r.1 i; rw [e]; exact h.2.1 j,
        fun i => by obtain ⟨j,e⟩ := range_basis r.2.1 i; rw [e]; exact h.2.2.1 j,
        fun i => by obtain ⟨j,e⟩ := range_basis r.2.2 i; rw [e]; exact h.2.2.2 j⟩

def form (T : Tables l m n) :
    (Fin l → K) →ₗ[K] (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] K where
  toFun x := {
    toFun y := {
      toFun z := trilinear T x y z
      map_add' := by intros; simp [trilinear,mul_add,Finset.sum_add_distrib]
      map_smul' := by
        intro c z
        simp only [trilinear, Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => by ring
    }
    map_add' := by intros; ext; simp [trilinear,mul_add,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro c y
      apply LinearMap.ext
      intro z
      change trilinear T x (c • y) z = c * trilinear T x y z
      simp only [trilinear,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => by ring
  }
  map_add' := by intros; ext; simp [trilinear,mul_add,add_mul,Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro y
    apply LinearMap.ext
    intro z
    change trilinear T (c • x) y z = c * trilinear T x y z
    simp only [trilinear,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ring

theorem expand (T : Tables l m n) (B : Bases K l m n)
    (x : Fin l → K) (y : Fin m → K) (z : Fin n → K) :
    trilinear T x y z = ∑ i, ∑ j, ∑ k,
      B.1.coord i x * (B.2.1.coord j y * (B.2.2.coord k z *
      trilinear T (B.1 i) (B.2.1 j) (B.2.2 k))) := by
  change form T x y z = _
  conv => lhs; rw [← B.1.sum_repr x]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  conv => lhs; rw [← B.2.1.sum_repr y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  conv => lhs; rw [← B.2.2.sum_repr z]
  simp only [map_sum,map_smul,smul_eq_mul,Finset.mul_sum,Basis.coord_apply]
  rfl

theorem transport (r : Related B p C q) (v : Covers (support T B) p) : Covers (support T C) q := by
  refine ⟨unit r v.1,?_⟩
  intro i j k live
  by_contra! small
  apply live
  rw [expand T B]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => ?_
  by_contra ne
  obtain ⟨x, ne⟩ := mul_ne_zero_iff.mp ne
  obtain ⟨y, ne⟩ := mul_ne_zero_iff.mp ne
  obtain ⟨z, h⟩ := mul_ne_zero_iff.mp ne
  exact small.not_ge ((v.2 a b c h).trans (add_le_add (add_le_add
    (r.1.holds i a x) (r.2.1.holds j b y)) (r.2.2.holds k c z)))

theorem Optimal.move (a : Optimal T B p w) (h : Related B p C q) : Optimal T C q w := by
  refine ⟨transport h a.1,?_⟩
  rw [← (sums (w := w) h).1, ← (sums (w := w) h).2]
  exact a.2

theorem unique (a : Optimal T B p w) (b : Optimal T C q w) : Related B p C q := by
  obtain ⟨x,u,xx,xy,-⟩ := simultaneous B.1 C.1 p.1 q.1
  obtain ⟨y,v,yx,yy,-⟩ := simultaneous B.2.1 C.2.1 p.2.1 q.2.1
  obtain ⟨z,w,zx,zy,-⟩ := simultaneous B.2.2 C.2.2 p.2.2 q.2.2
  have r : Related B p (x,y,z) p := ⟨xx,yx,zx⟩
  have s : Related C q (x,y,z) (u,v,w) := ⟨xy,yy,zy⟩
  have h := rigid (a.move r) (b.move s)
  rw [← h] at s
  exact ⟨fun R t => (r.1 R t).trans (s.1 R t).symm,
    fun R t => (r.2.1 R t).trans (s.2.1 R t).symm,
    fun R t => (r.2.2 R t).trans (s.2.2 R t).symm⟩

theorem square_eval (T : Tables l m n) (x : Fin l → K) (y : Fin m → K) (z : Fin n → K) :
    trilinear T (sq x) (sq y) (sq z) = (trilinear T x y z)^2 := by
  let : CharP K 2 := charP_of_injective_algebraMap (algebraMap F2 K).injective 2
  have h (a : F2) : frobenius K 2 (algebraMap F2 K a) = algebraMap F2 K a := by
    rw [frobenius_def, ← map_pow, show a^2 = a by revert a; decide]
  rw [← frobenius_def]
  simp only [trilinear, map_sum, map_mul,h]
  rfl

theorem extend_eval (T : Tables l m n) (x : Fin l → F2) (y : Fin m → F2) (z : Fin n → F2) :
    trilinear T (extend K x) (extend K y) (extend K z) =
      algebraMap F2 K (trilinear T x y z) := by
  simp [trilinear,extend]

def Extends (D : Bases F2 l m n) (U : Bases K l m n) :=
  (∀ i, extend K (D.1 i) = U.1 i) ∧ (∀ j, extend K (D.2.1 j) = U.2.1 j) ∧
    ∀ k, extend K (D.2.2 k) = U.2.2 k

theorem extend_support {D : Bases F2 l m n} (T : Tables l m n) (e : Extends D B) :
    support T D = support T B := by
  funext i j k
  unfold support
  rw [← e.1, ← e.2.1, ← e.2.2, extend_eval, map_ne_zero_iff _ (algebraMap F2 K).injective]

theorem invariant (a : Optimal T B p w) (h : support T B = support T C) : Related B p C p :=
  unique a ⟨h ▸ a.1,a.2⟩

/-- Squaring preserves the unique weighted flags. No surjectivity of
Frobenius and no choice of a rational point of a rank locus are needed. -/
theorem binary_frames (a : Optimal T B p w) :
    ∃ (D : Bases F2 l m n) (U : Bases K l m n) (r : Prices l m n),
      Extends D U ∧ Related B p U r ∧ Optimal T U r w ∧ Covers (support T D) r := by
  obtain ⟨x,hx⟩ := squared_basis B.1
  obtain ⟨y,hy⟩ := squared_basis B.2.1
  obtain ⟨z,hz⟩ := squared_basis B.2.2
  have h : support T B = support T (x,y,z) := by
    funext i j k
    simp only [support, hx, hy, hz, square_eval, ne_eq, sq_eq_zero_iff]
  have f := invariant a h
  obtain ⟨d,u,r,ex,rx,-⟩ := descent hx f.1
  obtain ⟨e,v,s,ey,ry,-⟩ := descent hy f.2.1
  obtain ⟨g,w,t,ez,rz,-⟩ := descent hz f.2.2
  have ext : Extends (d,e,g) (u,v,w) := ⟨ex,ey,ez⟩
  have rel : Related B p (u,v,w) (r,s,t) := ⟨rx,ry,rz⟩
  exact ⟨(d,e,g),(u,v,w),(r,s,t),ext,rel,a.move rel,
    by rw [extend_support T ext]; exact (a.move rel).1⟩

theorem lift_basis (d : Axes F2 l) (K : Type) [Field K] [Algebra F2 K] :
    ∃ b : Axes K l, ∀ i, extend K (d i) = b i := by
  let v := fun i => extend K (d i)
  have top : ⊤ ≤ Submodule.span K (Set.range v) := by
    rw [← (std K l).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have h : std K l i = ∑ j, algebraMap F2 K (d.repr (std F2 l i) j) • v j := by
      funext k
      have e := congrArg (algebraMap F2 K) (congrFun (d.sum_repr (std F2 l i)) k)
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_sum,map_mul] at e
      rw [show std K l i k = algebraMap F2 K (std F2 l i k) by simp [std,Pi.single_apply]]
      exact e.symm.trans (by simp only [v,extend,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply])
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)
  have li := linearIndependent_of_top_le_span_of_card_eq_finrank top (by rw [Module.finrank_pi])
  exact ⟨Basis.mk li top, fun i => by rw [Basis.mk_apply]⟩

theorem extend_feasible (K : Type) [Field K] [Algebra F2 K] (h : p ∈ feasible T F2) :
    p ∈ feasible T K := by
  obtain ⟨B,e⟩ := h
  obtain ⟨x,hx⟩ := lift_basis B.1 K
  obtain ⟨y,hy⟩ := lift_basis B.2.1 K
  obtain ⟨z,hz⟩ := lift_basis B.2.2 K
  have move : Extends B (x,y,z) := ⟨hx,hy,hz⟩
  exact ⟨(x,y,z),by rw [← extend_support T move]; exact e⟩

/-- The linear minimum with squared tie breaking is attained over the
binary field, with exactly the same two prices as over the extension. -/
theorem common_minimum (T : Tables l m n) (K : Type) [Field K] [Algebra F2 K] (w : ℝ := 1) :
    ∃ (D : Bases F2 l m n) (U : Bases K l m n) (p : Prices l m n),
      Extends D U ∧ Optimal T D p w ∧ Optimal T U p w := by
  obtain ⟨B,q,h⟩ := minimum T K w
  obtain ⟨D,U,p,e,-,opt,cover⟩ := binary_frames h
  exact ⟨D,U,p,e,⟨cover,fun q hq => opt.2 _ (extend_feasible K hq)⟩,opt⟩

end
end BinaryTensorFPT.Descent

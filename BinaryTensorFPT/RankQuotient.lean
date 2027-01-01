import BinaryTensorFPT.KernelSearch

/-! # A polynomial bound for the surviving dimensions of a binary box -/

namespace BinaryTensorFPT.RankQuotient

open Module BinaryBox

noncomputable section
open scoped Classical

variable {E F G : Type} [AddCommGroup E] [Module F2 E]
  [AddCommGroup F] [Module F2 F] [AddCommGroup G] [Module F2 G]
  [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G]
  {T : Form E F G} {L H X D : Plane E} {Y P : Plane F} {Z Q : Plane G} {b k m : ℕ}

def small (T : Form E F G) (v : E) (b : ℕ) := rk (T v) ⊤ ⊤ ≤ b

def generated (T : Form E F G) (L : Plane E) (b : ℕ) :=
  ∀ X : Plane E, (∀ v ∈ L, small T v b → v ∈ X) → L ≤ X

def retained (T : Form E F G) (L H : Plane E) (b : ℕ) :=
  L ⊔ Submodule.span F2 {v | v ∈ H ∧ small T v (b*(b+1))}

def limit (b : ℕ) := b+2*b*b*(b+1)

omit [FiniteDimensional F2 E] [FiniteDimensional F2 G] in
theorem add {u v : E} (p : small T u b) (q : small T v k) : small T (u+v) (b+k) := by
  have h := rank_pair (T (u+v)) (T u) ⊤ ⊤
  rw [← map_add,← add_assoc,vec_add_self,zero_add] at h
  unfold small at *
  omega

omit [FiniteDimensional F2 E] in
theorem witness (s : Van T X Y Z) (price : codim Y + codim Z ≤ b) (x : E) (hx : x ∈ X) :
    small T x b := by
  have h := step_drop (show Y ≤ ⊤ from le_top) (show Z ≤ ⊤ from le_top)
    (A := T x) (s x hx)
  rw [price_top,price_top] at h
  unfold small
  omega

omit [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
theorem meet (d : b < finrank F2 H) (a : codim X ≤ b) (ok : ∀ x ∈ X, small T x b) :
    ∃ x ∈ H, x ≠ 0 ∧ small T x b := by
  have := Submodule.finrank_sup_add_finrank_inf_eq H X
  have := Submodule.finrank_le (H ⊔ X : Plane E)
  have := X.finrank_quotient_add_finrank
  unfold codim at a
  have pos : 0 < finrank F2 (H ⊓ X : Plane E) := by omega
  obtain ⟨x,hx,ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show H ⊓ X ≠ (⊥ : Plane E) by intro z; rw [z,finrank_bot] at pos; omega)
  exact ⟨x,hx.1,ne,ok x hx.2⟩

omit [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
theorem enlarge {v : E} (x : X ≤ D) (hd : v ∈ D) (ne : v ∉ X) :
    X ⊔ Submodule.span F2 {v} ≤ D ∧
    price D (X ⊔ Submodule.span F2 {v}) < price D X := by
  have le : X ⊔ Submodule.span F2 {v} ≤ D :=
    sup_le x ((Submodule.span_singleton_le_iff_mem _ _).mpr hd)
  have lt : X < X ⊔ Submodule.span F2 {v} :=
    lt_of_le_not_ge le_sup_left fun h => ne (h (Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self v)))
  have := Submodule.finrank_lt_finrank_of_lt lt
  have := Submodule.finrank_mono le
  refine ⟨le,?_⟩
  unfold price
  omega

omit [FiniteDimensional F2 G] in
/-- At most the codimension of X generators are needed modulo X. -/
theorem rank_span (gen : generated T L k) (n : ℕ) (a : price ⊤ X ≤ n)
    (ok : ∀ x ∈ X, small T x m) :
    ∀ x ∈ X ⊔ L, small T x (m+n*k) := by
  induction n generalizing X m with
  | zero =>
    have full : X = ⊤ := Submodule.eq_of_le_of_finrank_le le_top (by unfold price at a; omega)
    simpa only [full,top_sup_eq,zero_mul,add_zero] using
      (show ∀ x ∈ X, small T x m from ok)
  | succ n ih =>
    by_cases incl : L ≤ X
    · rw [sup_eq_left.mpr incl]
      intro x hx
      exact (ok x hx).trans (Nat.le_add_right _ _)
    have e : ¬∀ v ∈ L, small T v k → v ∈ X := fun h => incl (gen X h)
    push Not at e
    obtain ⟨v,hv,lo,ne⟩ := e
    let W := X ⊔ Submodule.span F2 {v}
    have lt : price ⊤ W < price ⊤ X := (enlarge le_top Submodule.mem_top ne).2
    have cap : ∀ x ∈ W, small T x (m+k) := by
      intro x hx
      obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
      rcases f2_eq_zero_or_one c with z|one
      · rw [z,zero_smul,add_zero]
        exact (ok u hu).trans (Nat.le_add_right _ _)
      rw [one,one_smul]
      exact add (ok u hu) lo
    rw [Nat.succ_mul,← add_assoc m,add_right_comm m]
    exact fun x hx => ih (X := W) (by omega) cap x (sup_le_sup_right le_sup_left L hx)

omit [FiniteDimensional F2 G] in
theorem preserve (gen : generated T L b) (split : L ⊔ H = ⊤)
    (a : codim X ≤ b) (ok : ∀ x ∈ X, small T x b) : X ≤ retained T L H b := by
  intro x hx
  obtain ⟨u,hu,v,hv,eq⟩ := Submodule.mem_sup.mp
    (show x ∈ L ⊔ H by rw [split]; exact Submodule.mem_top)
  have mem : v ∈ X ⊔ L := by
    have e : x+u = v := by rw [← eq,add_right_comm,vec_add_self,zero_add]
    rw [← e]
    exact Submodule.add_mem_sup hx hu
  have lo := rank_span gen b (by rwa [price_top]) ok v mem
  rw [show b+b*b = b*(b+1) by ring] at lo
  exact Submodule.mem_sup.mpr ⟨u,hu,v,Submodule.subset_span ⟨hv,lo⟩,eq⟩

omit [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
theorem retained_generated (gen : generated T L b) :
    generated T (retained T L H b) (b*(b+1)) := by
  intro X test
  refine sup_le (gen _ fun v hv lo => test v (Submodule.mem_sup_left hv) ?_) ?_
  · exact lo.trans (by rw [Nat.mul_succ]; omega)
  apply Submodule.span_le.mpr
  intro v hv
  exact test v (Submodule.mem_sup_right (Submodule.subset_span hv)) hv.2

omit [FiniteDimensional F2 G] in
/-- Fill one slot by a generating list. Only the additional generators
modulo Y contribute new equations in the first slot. -/
theorem fill (gen : generated T.flip P k) (y : Y ≤ P) (v : Van T X Y Z) :
    ∃ U ≤ X, Van T U P Z ∧ codim U ≤ codim X + price P Y * k := by
  induction e : price P Y using Nat.strong_induction_on generalizing X Y with
  | h n ih =>
    by_cases all : P ≤ Y
    · exact ⟨X,le_rfl,fun a ha j hj => v a ha j (all hj),Nat.le_add_right _ _⟩
    have bad : ¬∀ a ∈ P, small T.flip a k → a ∈ Y := fun f => all (gen _ f)
    push Not at bad
    obtain ⟨a,ha,lo,ne⟩ := bad
    let W := Y ⊔ Submodule.span F2 {a}
    let R := rad (T.flip a) ⊤ ⊤
    have c : codim R ≤ k := (price_top R).symm.le.trans lo
    have lt : price P W < n := (enlarge y ha ne).2.trans_eq e
    have van : Van T (X ⊓ R) W Z := by
      intro i hi j hj l hl
      obtain ⟨s,hs,t,ht,rfl⟩ := Submodule.mem_sup.mp hj
      obtain ⟨u,rfl⟩ := Submodule.mem_span_singleton.mp ht
      have h0 : T i a l = 0 := (mem_rad.mp hi.2).2 l Submodule.mem_top
      simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,v i hi.1 s hs l hl,
        h0,smul_zero,add_zero]
    obtain ⟨U,u,h,cost⟩ := ih _ lt (enlarge y ha ne).1 van rfl
    refine ⟨U,u.trans inf_le_left,h,?_⟩
    have := codim_inf_le_add X R
    have step := Nat.mul_le_mul_right k (show price P W + 1 ≤ n from lt)
    rw [Nat.succ_mul] at step
    omega

theorem active (x : X ≤ D) (y : Y ≤ P) (z : Z ≤ Q) (v : Van T X Y Z)
    (bound : codim X ≤ b) (ly : codim Y ≤ b) (lz : codim Z ≤ b)
    (p : generated T.flip P (b*(b+1))) (q : generated (third T) Q (b*(b+1))) :
    ∃ U ≤ D, Van T U P Q ∧ price D U ≤ limit b := by
  obtain ⟨U,u,left,c⟩ := fill p y v
  have right : Van (third T).flip U Z P := fun i hi j hj l hl => left i hi l hl j hj
  obtain ⟨W,w,van,cost⟩ := fill (T := (third T).flip) q z right
  refine ⟨W,w.trans (u.trans x),fun i hi j hj l hl => van i hi l hl j hj,?_⟩
  have sub (D R : Plane E) : price D R ≤ codim R := by
    rw [← price_top]
    exact Nat.sub_le_sub_right (Submodule.finrank_mono le_top) _
  have py : price P Y ≤ b := by
    rw [← price_top] at ly
    exact (Nat.sub_le_sub_right (Submodule.finrank_mono le_top) _).trans ly
  have pz : price Q Z ≤ b := by
    rw [← price_top] at lz
    exact (Nat.sub_le_sub_right (Submodule.finrank_mono le_top) _).trans lz
  calc
    _ ≤ codim W := sub _ _
    _ ≤ codim U + price Q Z * (b*(b+1)) := cost
    _ ≤ codim X + price P Y * (b*(b+1)) + price Q Z * (b*(b+1)) :=
      Nat.add_le_add_right c _
    _ ≤ b + b*(b*(b+1)) + b*(b*(b+1)) := by gcongr
    _ = limit b := by unfold limit; ring

/-- A radical contains the plane in the previous bound, so its complement
in the retained slot has dimension at most b + 2 b² (b+1). -/
theorem dimension {R A : Plane E} (x : X ≤ D) (y : Y ≤ P) (z : Z ≤ Q) (v : Van T X Y Z)
    (bound : codim X ≤ b) (ly : codim Y ≤ b) (lz : codim Z ≤ b)
    (p : generated T.flip P (b*(b+1))) (q : generated (third T) Q (b*(b+1)))
    (radical : ∀ u ∈ D, (∀ i ∈ P, ∀ j ∈ Q, T u i j = 0) → u ∈ R)
    (split : R ⊔ A = D) (apart : R ⊓ A = ⊥) : finrank F2 A ≤ limit b := by
  obtain ⟨U,u,van,c⟩ := active x y z v bound ly lz p q
  have le : U ≤ R := fun i hi => radical i (u hi) (van i hi)
  have h := Submodule.finrank_sup_add_finrank_inf_eq R A
  rw [split,apart,finrank_bot] at h
  have := Submodule.finrank_mono le
  unfold price at c
  omega

omit [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
/-- Equations defining a retained slot are already charged to its
witness. Passing to any further complement cannot increase the price. -/
theorem restrict_price (x : X ≤ D) (a : H ≤ D) :
    codim D + price H (X ⊓ H) ≤ codim X := by
  have := Submodule.finrank_sup_add_finrank_inf_eq X H
  have := Submodule.finrank_mono (sup_le x a)
  have := Submodule.finrank_mono x
  have := Submodule.finrank_le D
  rw [← price_top,← price_top]
  unfold price
  rw [finrank_top]
  omega

omit [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
theorem lift_price (split : L ⊔ H = D) (apart : L ⊓ H = ⊥) (x : X ≤ H) :
    codim (L ⊔ X) = codim D + price H X := by
  have f := Submodule.finrank_sup_add_finrank_inf_eq L H
  have g := Submodule.finrank_sup_add_finrank_inf_eq L X
  have a : L ⊓ X = ⊥ := bot_unique ((inf_le_inf_left L x).trans apart.le)
  rw [split,apart,finrank_bot] at f
  rw [a,finrank_bot] at g
  have := Submodule.finrank_le D
  have := Submodule.finrank_mono x
  rw [← price_top,← price_top]
  unfold price
  rw [finrank_top]
  omega

variable {A R : Plane E} {B S : Plane F} {C U : Plane G}

omit [FiniteDimensional F2 E] [FiniteDimensional F2 F] [FiniteDimensional F2 G] in
theorem lift_van (x : X ≤ D) (y : Y ≤ P) (z : Z ≤ Q)
    (s : S ≤ P) (u : U ≤ Q)
    (r₁ : Van T R P Q) (r₂ : Van T D S Q) (r₃ : Van T D P U)
    (v : Van T X Y Z) : Van T (R ⊔ X) (S ⊔ Y) (U ⊔ Z) := by
  intro i hi j hj l hl
  simp only [Van,VanishingBox] at r₁ r₂ r₃ v
  have p := sup_le s y hj
  have q := sup_le u z hl
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hi
  change T (a+b) j l = 0
  rw [map_add,LinearMap.add_apply,LinearMap.add_apply,r₁ a ha _ p _ q,zero_add]
  obtain ⟨c,hc,d,hd,rfl⟩ := Submodule.mem_sup.mp hj
  rw [map_add,LinearMap.add_apply,r₂ b (x hb) c hc _ q,zero_add]
  obtain ⟨e,he,f,hf,rfl⟩ := Submodule.mem_sup.mp hl
  rw [map_add,r₃ b (x hb) d (y hd) e he,v _ hb _ hd _ hf,add_zero]

theorem child (x : X ≤ D) (y : Y ≤ P) (z : Z ≤ Q) (a : A ≤ D) (f : B ≤ P) (c : C ≤ Q)
    (v : Van T X Y Z) (h : codim X + codim Y + codim Z ≤ b) :
    codim D + codim P + codim Q ≤ b ∧
      Feasible T A B C (b-(codim D+codim P+codim Q)) := by
  have := restrict_price x a
  have := restrict_price y f
  have := restrict_price z c
  exact ⟨by omega,X ⊓ A,inf_le_right,Y ⊓ B,inf_le_right,Z ⊓ C,inf_le_right,
    fun i hi j hj l hl => v i hi.1 j hj.1 l hl.1,by omega⟩

theorem restore (d : R ⊔ A = D) (p : S ⊔ B = P) (q : U ⊔ C = Q)
    (e : R ⊓ A = ⊥) (f : S ⊓ B = ⊥) (g : U ⊓ C = ⊥)
    (r₁ : Van T R P Q) (r₂ : Van T D S Q) (r₃ : Van T D P U)
    (paid : codim D + codim P + codim Q ≤ b)
    (hit : Feasible T A B C (2*(b-(codim D+codim P+codim Q)))) :
    Feasible T ⊤ ⊤ ⊤ (2*b) := by
  obtain ⟨X,x,Y,y,Z,z,van,h⟩ := hit
  have da := le_sup_right.trans d.le
  have pb := le_sup_right.trans p.le
  have qc := le_sup_right.trans q.le
  refine ⟨R ⊔ X,le_top,S ⊔ Y,le_top,U ⊔ Z,le_top,
    lift_van (x.trans da) (y.trans pb) (z.trans qc) (le_sup_left.trans p.le)
      (le_sup_left.trans q.le) r₁ r₂ r₃ van,?_⟩
  rw [price_top,price_top,price_top,lift_price d e x,lift_price p f y,lift_price q g z]
  omega

end

end BinaryTensorFPT.RankQuotient

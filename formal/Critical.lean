module

public import Bridge

/-! Edges and colourings used in the witness argument. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917

abbrev Color := Fin 5

variable {V : Type}

/-- Edge-critical at six colours. A graph may include isolated vertices.
A deletion permits a proper five-colouring, but the original graph does not. -/
structure Critical (V : Type) where
  adj : V → V → Prop
  symm : ∀ {x y}, adj x y → adj y x
  loopless : ∀ x, ¬adj x x
  bad : ∀ f : V → Color, ∃ i j, adj i j ∧ f i = f j
  delete : ∀ {x y}, adj x y → ∃ f : V → Color,
    ∀ {i j}, adj i j → f i = f j → (i=x ∧ j=y) ∨ (i=y ∧ j=x)

namespace Critical
variable (G : Critical V) {x y i j a b c : V} {f : V → Color}

@[expose] def Good (x y : V) (f : V → Color) : Prop :=
  ∀ ⦃i j⦄, G.adj i j → f i = f j → (i=x ∧ j=y) ∨ (i=y ∧ j=x)

theorem Good.common (good : G.Good x y f) : f x = f y := by
  obtain ⟨i,j,e,eq⟩ := G.bad f
  rcases good e eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact eq
  · exact eq.symm

theorem Good.swap (good : G.Good x y f) : G.Good y x f := by
  intro i j e eq
  exact (good e eq).symm

theorem Good.diff (good : G.Good x y f) (e : G.adj i j)
    (hx : i ≠ x) (hy : i ≠ y) : f i ≠ f j := by
  intro h
  rcases good e h with h | h
  · exact hx h.1
  · exact hy h.1

theorem Good.witness (good : G.Good x y f) (k : Color) :
    ∃ w, G.adj x w ∧ f w = k := by
  obtain ⟨i,j,e,h⟩ := G.bad (fun v => if v=x then k else f v)
  by_cases hi : i=x
  · subst i
    have hj : j ≠ x := fun h' => G.loopless x (h' ▸ e)
    exact ⟨j,e,by simpa [hj] using h.symm⟩
  by_cases hj : j=x
  · subst j
    exact ⟨i,G.symm e,by simpa [hi] using h⟩
  simp [hi,hj] at h
  rcases good e h with t|t
  · exact (hi t.1).elim
  · exact (hj t.2).elim

@[expose] def Independent (U : Finset V) : Prop :=
  ∀ i ∈ U, ∀ j ∈ U, ¬ G.adj i j

@[expose] def Triangle (a b c : V) : Prop :=
  G.adj a b ∧ G.adj a c ∧ G.adj b c

variable [Fintype V]

@[expose] def X (a b c : V) : Finset V :=
  Finset.univ.filter fun v => v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ ¬ G.adj v a

@[expose] def Y (a b c : V) : Finset V :=
  (G.X a b c).filter fun v => G.adj v b ∧ G.adj v c

@[expose] def miss (U W : Finset V) : ℕ :=
  Fintype.card (Bridge.Missing (fun x : U => fun y : W => G.adj x.val y.val))

theorem memY {z : V} (hz : z ∈ G.Y a b c) :
    (z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ ¬G.adj z a) ∧ G.adj z b ∧ G.adj z c := by
  simpa only [Y,X,mem_filter,mem_univ,true_and] using hz

omit [Fintype V] in
theorem adjacent_diff (e : G.adj i j) : i ≠ j := by
  intro h; exact G.loopless i (h ▸ e)

omit [Fintype V] in
theorem distinct6 {o p q c r s : Color}
    (po : p ≠ o) (qo : q ≠ o) (co : c ≠ o)
    (pq : p ≠ q) (pc : p ≠ c) (qc : q ≠ c)
    (rp : r ≠ p) (rq : r ≠ q) (rc : r ≠ c) (ro : r ≠ o)
    (sp : s ≠ p) (sq : s ≠ q) (sc : s ≠ c) (so : s ≠ o) : r = s := by
  by_contra rs
  have h := Finset.card_le_univ ({r,s,p,q,c,o} : Finset Color)
  simp [Finset.card_insert_of_notMem, rs,po,qo,co,pq,pc,qc,rp,rq,rc,ro,sp,sq,sc,so,
    Color] at h

@[expose] def touch (U : Finset V) (a b c : V) : Finset V :=
  (G.X a b c).filter fun w => ∃ z ∈ U, G.adj z w

@[expose] def tests (U : Finset V) (a b c : V) :
    ↥(G.touch U a b c) → Finset ↥U := fun w =>
  Finset.univ.filter fun i => G.adj i.val w.val

theorem witness_set (good : G.Good x y f)
    (tri : G.Triangle a b c) (left : x ∈ G.Y a b c)
    (right : y ∈ G.Y b a c) {U : Finset V}
    (sub : U ⊆ G.Y a b c) (hx : x ∈ U) :
    ∃ w, (⟨x,hx⟩ : U) ∈ G.tests U a b c w ∧
       ∀ i ∈ G.tests U a b c w,
         f i.val ≠ f a ∧ f i.val ≠ f b ∧ f i.val ≠ f c := by
  obtain ⟨⟨xa,xb,xc,na⟩,_,_⟩ := G.memY left
  obtain ⟨⟨yb,ya,yc,_⟩,ey,_⟩ := G.memY right
  obtain ⟨w,e,fw⟩ := Good.witness G good (f a)
  have wa : w ≠ a := fun e' => na (e' ▸ e)
  have wb : w ≠ b :=
    fun e' => Good.diff G good tri.1 xa.symm ya.symm (e' ▸ fw.symm)
  have wc : w ≠ c :=
    fun e' => Good.diff G good tri.2.1 xa.symm ya.symm (e' ▸ fw.symm)
  have nw : ¬ G.adj w a :=
    fun e' => Good.diff G good (G.symm e') xa.symm ya.symm fw.symm
  have outside : w ∈ G.touch U a b c := by
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,wa,wb,wc,nw⟩,x,hx,e⟩
  refine ⟨⟨w,outside⟩,mem_filter.mpr ⟨mem_univ _,e⟩,?_⟩
  intro i hi
  have ew : G.adj i.val w := (mem_filter.mp hi).2
  obtain ⟨_,ib,ic⟩ := G.memY (sub i.property)
  refine ⟨?_,(Good.diff G good (G.symm ib) xb.symm yb.symm).symm,
    (Good.diff G good (G.symm ic) xc.symm yc.symm).symm⟩
  rw [← fw]
  exact (Good.diff G good (G.symm ew) (G.adjacent_diff e).symm
    (fun wy => nw (wy ▸ ey))).symm

theorem colored_rectangle (tri : G.Triangle a b c)
    {U W : Finset V}
    (su : U ⊆ G.Y a b c) (sw : W ⊆ G.Y b a c) :
    Bridge.Separates (G.tests U a b c) (G.tests W b a c)
      (fun x y => G.adj x.val y.val) := by
  intro x y he
  obtain ⟨f,h⟩ := G.delete he
  have good : G.Good x.val y.val f := @h
  have rev : G.Triangle b a c := ⟨G.symm tri.1,tri.2.2,tri.2.1⟩
  have hx := su x.property
  have hy := sw y.property
  obtain ⟨u,xu,fu⟩ := G.witness_set good tri hx hy su x.property
  obtain ⟨v,yv,fv⟩ := G.witness_set (Good.swap G good) rev hy hx sw y.property
  obtain ⟨⟨xa,xb,xc,nax⟩,eb,ec⟩ := G.memY hx
  obtain ⟨⟨yb,ya,yc,nb⟩,ea,_⟩ := G.memY hy
  have ax : f a ≠ f x.val := by
    rw [Good.common G good]
    exact Good.diff G good (G.symm ea) xa.symm ya.symm
  have bx := Good.diff G good (G.symm eb) xb.symm yb.symm
  have cx := Good.diff G good (G.symm ec) xc.symm yc.symm
  have ab := Good.diff G good tri.1 xa.symm ya.symm
  have ac := Good.diff G good tri.2.1 xa.symm ya.symm
  have bc := Good.diff G good tri.2.2 xb.symm yb.symm
  refine ⟨u,v,(fun i => if f i.val = f x.val then 1 else 0),
    (fun j => if f j.val = f x.val then 0 else 1),xu,yv,?_,?_⟩
  · simp [Good.common G good]
  intro i hi j hj e hdiff
  obtain ⟨ia,ib,ic⟩ := fu i hi
  obtain ⟨jb,ja,jc⟩ := fv j hj
  have neq : f i.val ≠ f j.val := by
    intro eq
    rcases good e eq with ⟨ii,jj⟩|⟨ii,_⟩
    · exact hdiff.elim (fun h => h (Subtype.ext ii)) (fun h => h (Subtype.ext jj))
    · have hnot := (G.memY (su i.property)).1.2.2.2
      rw [ii] at hnot
      exact hnot ea
  by_cases li : f i.val = f x.val
  · have rj : f j.val ≠ f x.val := fun h' => neq (li.trans h'.symm)
    simp [li,rj]
  · have rj : f j.val = f x.val := by
      by_contra rj
      exact neq (distinct6 ax bx cx ab ac bc ia ib ic li ja jb jc rj)
    simp [li,rj]

/-- The witness count needs no independence on either side. -/
theorem rank_touch (tri : G.Triangle a b c)
    {U W : Finset V} (su : U ⊆ G.Y a b c) (sw : W ⊆ G.Y b a c) :
    (U.card - (G.touch U a b c).card) * (W.card - (G.touch W b a c).card)
      ≤ G.miss U W := by
  have t := Bridge.rank_bound _ _ _ (G.colored_rectangle tri su sw)
  rw [Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at t
  exact t

theorem independent_touch {U : Finset V} (hu : G.Independent U) (su : U ⊆ G.Y a b c) :
    2 * U.card - (G.X a b c).card ≤ U.card - (G.touch U a b c).card := by
  have sub : G.touch U a b c ⊆ G.X a b c \ U := by
    intro w hw
    obtain ⟨h,z,hz,e⟩ := mem_filter.mp hw
    exact mem_sdiff.mpr ⟨h,fun hw' => hu z hz w hw' e⟩
  have f := card_le_card sub
  have u : U ⊆ G.X a b c := su.trans (filter_subset _ _)
  rw [card_sdiff_of_subset u] at f
  have e := card_le_card u
  omega

theorem rank_rectangle (tri : G.Triangle a b c)
    {U W : Finset V} (hu : G.Independent U) (hw : G.Independent W)
    (su : U ⊆ G.Y a b c) (sw : W ⊆ G.Y b a c) :
    (2 * U.card - (G.X a b c).card) * (2 * W.card - (G.X b a c).card)
      ≤ G.miss U W :=
  (Nat.mul_le_mul (G.independent_touch hu su) (G.independent_touch hw sw)).trans
    (G.rank_touch tri su sw)

end Critical
end Erdos917

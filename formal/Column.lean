module

public import Critical

/-! Missing pairs and witnesses selected by deleting an edge from the triangle
to an external column. -/
public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical
variable {V : Type} [Fintype V] (G : Critical V) {a b c r s y z : V}

@[expose] def defect (B : Finset V) (x : V) : ℕ :=
  (B.filter fun w => ¬G.adj x w).card

@[expose] def shared (B : Finset V) (r s : V) : Finset V :=
  B.filter fun w => G.adj r w ∧ G.adj s w

theorem private_column (tri : G.Triangle a b c)
    (hr : r ∈ G.Y a b c) (hs : s ∈ G.Y a b c) (e : G.adj r s)
    {B : Finset V} (ind : G.Independent B) (sub : B ⊆ G.Y b a c)
    (hy : y ∈ G.shared B r s) :
    ∃ w ∈ G.X b a c \ B, G.adj y w ∧
      ∀ z ∈ G.shared B r s, G.adj z w → z = y := by
  obtain ⟨iny,ry,sy⟩ := mem_filter.mp hy
  obtain ⟨⟨yb,ya,yc,ny⟩,ey,_⟩ := G.memY (sub iny)
  obtain ⟨⟨ra,_,_,_⟩,rb,rc⟩ := G.memY hr
  obtain ⟨⟨sa,_,_,_⟩,sb,sc⟩ := G.memY hs
  obtain ⟨f,h⟩ := G.delete ey
  have good : G.Good y a f := @h
  have same := Good.common G good
  obtain ⟨w,ew,fw⟩ := Good.witness G good (f b)
  have by' := yb.symm
  have ba := (G.adjacent_diff tri.1).symm
  have fb := Good.diff G good (G.symm tri.1) by' ba
  have fc := Good.diff G good (G.symm tri.2.1) yc.symm (G.adjacent_diff tri.2.1).symm
  have fbc := Good.diff G good tri.2.2 by' ba
  have wb : w ≠ b := fun eq => ny (eq ▸ ew)
  have wa : w ≠ a := fun eq => fb (eq ▸ fw.symm)
  have wc : w ≠ c := fun eq => fbc (eq ▸ fw.symm)
  have nw : ¬ G.adj w b := fun hw => Good.diff G good (G.symm hw) by' ba fw.symm
  refine ⟨w,mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,wb,wa,wc,nw⟩,
    fun hw => ind y iny w hw ew⟩,ew,?_⟩
  intro z hz zw
  obtain ⟨inz,rz,sz⟩ := mem_filter.mp hz
  obtain ⟨⟨_,za,_,_⟩,ez,zc⟩ := G.memY (sub inz)
  by_contra zy
  have rny := G.adjacent_diff ry
  have sny := G.adjacent_diff sy
  have fr := Good.diff G good ry rny ra
  have fs := Good.diff G good sy sny sa
  rw [same] at fr fs
  have fz := Good.diff G good zw zy za
  rw [fw] at fz
  apply Good.diff G good rz rny ra
  exact distinct6 fb fc fs fbc (Good.diff G good sb sny sa).symm
    (Good.diff G good sc sny sa).symm (Good.diff G good rb rny ra)
    (Good.diff G good rc rny ra) (Good.diff G good e rny ra) fr fz
    (Good.diff G good zc zy za) (Good.diff G good sz sny sa).symm (Good.diff G good ez zy za)

theorem shared_bound (tri : G.Triangle a b c)
    (hr : r ∈ G.Y a b c) (hs : s ∈ G.Y a b c) (e : G.adj r s)
    {B : Finset V} (ind : G.Independent B) (sub : B ⊆ G.Y b a c) :
    (G.shared B r s).card ≤ (G.X b a c).card - B.card := by
  let S := G.shared B r s
  have h : ∀ y : S, ∃ w : ↥(G.X b a c \ B), G.adj y.val w.val ∧
      ∀ z : S, G.adj z.val w.val → z = y := by
    intro y
    obtain ⟨w,hw,ew,only⟩ := G.private_column tri hr hs e ind sub y.property
    exact ⟨⟨w,hw⟩,ew,fun z ez => Subtype.ext (only z z.property ez)⟩
  let f := fun y : S => (h y).choose
  have inj : Function.Injective f := by
    intro x y heq
    have adj : G.adj x.val (f x).val := (h x).choose_spec.1
    rw [heq] at adj
    exact (h y).choose_spec.2 x adj
  have bound := Fintype.card_le_of_injective f inj
  have inc : B ⊆ G.X b a c := sub.trans (filter_subset _ _)
  rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset inc] at bound
  exact bound

theorem defect_pair (tri : G.Triangle a b c)
    (hr : r ∈ G.Y a b c) (hs : s ∈ G.Y a b c) (e : G.adj r s)
    {B : Finset V} (ind : G.Independent B) (sub : B ⊆ G.Y b a c) :
    2 * B.card - (G.X b a c).card ≤ G.defect B r + G.defect B s := by
  have h₀ := G.shared_bound tri hr hs e ind sub
  have incl : B ⊆ G.X b a c := sub.trans (filter_subset _ _)
  have h₁ := card_le_card incl
  let R := B.filter fun w => ¬G.adj r w
  let T := B.filter fun w => ¬G.adj s w
  have h₂ : B ⊆ G.shared B r s ∪ (R ∪ T) := by
    intro w hw
    by_cases hrw : G.adj r w
    · by_cases hsw : G.adj s w
      · exact mem_union_left _ (mem_filter.mpr ⟨hw,hrw,hsw⟩)
      exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hw,hsw⟩))
    exact mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hw,hrw⟩))
  have h₃ := (card_le_card h₂).trans (card_union_le _ _)
  have h₄ := card_union_le R T
  change _ ≤ R.card + T.card
  omega

end Erdos917.Critical

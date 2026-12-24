module

public import FourClique

/-! Finite bounds in Corollary 7. We count all labelled edge-preserving maps. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

variable {V : Type} [Fintype V] (G : Critical V)

@[expose] def Anchor (r : Idx → V) : Prop := ∀ ⦃i j⦄, i ≠ j → G.adj (r i) (r j)

@[expose] def exceptional (b : ℕ) : Finset (Idx → V) :=
  univ.filter fun r => G.Anchor r ∧ ¬∃ K : G.Frame, K.v = r ∧ K.C.card ≤ b

@[expose] def fives : Finset ((Idx → V) × V) :=
  univ.filter fun t => G.Anchor t.1 ∧ ∀ i, G.adj t.2 (t.1 i)

/-- The universal edge is `r 0, r 1`. The cycle runs through
`r 2, x, z, y, r 3` in that order. Additional edges are permitted. -/
@[expose] def Joins (r : Idx → V) (x z y : V) : Prop :=
  G.Anchor r ∧
  G.adj x (r 0) ∧ G.adj x (r 1) ∧ G.adj x (r 2) ∧
  G.adj y (r 0) ∧ G.adj y (r 1) ∧ G.adj y (r 3) ∧
  G.adj z (r 0) ∧ G.adj z (r 1) ∧ G.adj z x ∧ G.adj z y

@[expose] def joins : Finset ((Idx → V) × V × V × V) :=
  univ.filter fun t => G.Joins t.1 t.2.1 t.2.2.1 t.2.2.2

theorem mem_exceptional {b : ℕ} {r : Idx → V} :
    r ∈ G.exceptional b ↔ G.Anchor r ∧ ¬∃ K : G.Frame, K.v = r ∧ K.C.card ≤ b := by
  simp [exceptional]

theorem mem_fives {r : Idx → V} {x : V} :
    (r,x) ∈ G.fives ↔ G.Anchor r ∧ ∀ i, G.adj x (r i) := by simp [fives]

theorem mem_joins {r : Idx → V} {x z y : V} :
    (r,x,z,y) ∈ G.joins ↔ G.Joins r x z y := by simp [joins]

section Local
variable {G} (K : G.Frame) {x z y : V} {i : Idx}

theorem ban_five (h : ∀ i, G.adj x (K.v i)) : x ∈ K.C := by
  by_contra hx
  obtain ⟨i,hi⟩ := card_pos.mp (K.nonzero hx)
  exact K.memS.mp hi (h i)

theorem one_mask (hx : x ∉ K.C) (h : ∀ j, j ≠ i → G.adj x (K.v j)) : x ∈ K.Y i := by
  obtain ⟨a,ha⟩ := card_pos.mp (K.nonzero hx)
  have f (j : Idx) (hj : j ∈ K.S x) : j = i := by
    by_contra ne
    exact K.memS.mp hj (h j ne)
  apply K.memY.mpr
  refine ⟨hx,?_⟩
  ext j
  rw [mem_singleton]
  exact ⟨f j,fun e => ((f a ha).trans e.symm) ▸ ha⟩

/-- Even on a non-induced copy, no preliminary estimate for `K₅` is
needed. The two outer vertices must be singletons. The middle vertex
would touch every position of its mask. -/
theorem ban_join (h : G.Joins K.v x z y) : x ∈ K.C ∨ z ∈ K.C ∨ y ∈ K.C := by
  by_contra! hC
  obtain ⟨hx,hz,hy⟩ := hC
  obtain ⟨_,x0,x1,x2,y0,y1,y3,z0,z1,zx,zy⟩ := h
  have a : x ∈ K.Y 3 := by
    apply one_mask K hx
    intro j ne
    have split : j = 0 ∨ j = 1 ∨ j = 2 :=
      (by decide : ∀ j : Idx, j ≠ 3 → j = 0 ∨ j = 1 ∨ j = 2) j ne
    rcases split with rfl|rfl|rfl <;> assumption
  have b : y ∈ K.Y 2 := by
    apply one_mask K hy
    intro j ne
    have split : j = 0 ∨ j = 1 ∨ j = 3 :=
      (by decide : ∀ j : Idx, j ≠ 2 → j = 0 ∨ j = 1 ∨ j = 3) j ne
    rcases split with rfl|rfl|rfl <;> assumption
  have only (i : Idx) (hi : i ∈ K.S z) : i = 2 ∨ i = 3 := by
    have n0 : i ≠ 0 := fun e => K.memS.mp hi (e.symm ▸ z0)
    have n1 : i ≠ 1 := fun e => K.memS.mp hi (e.symm ▸ z1)
    exact (by decide : ∀ i : Idx, i ≠ 0 → i ≠ 1 → i = 2 ∨ i = 3) i n0 n1
  have cap : (K.S z).card < 4 := by
    have sub : K.S z ⊆ {2,3} := by
      intro i hi
      rw [mem_insert,mem_singleton]
      exact only i hi
    exact lt_of_le_of_lt (card_le_card sub) (by decide)
  have sub : K.S z ⊆ K.T z := by
    intro i hi
    apply K.memT.mpr
    refine ⟨hi,?_⟩
    rcases only i hi with rfl|rfl
    · exact ⟨y,b,zy⟩
    · exact ⟨x,a,zx⟩
  exact (not_lt.mpr (card_le_card sub)) (K.short hz cap)

end Local

/-- Count by ordered anchors. Each exceptional anchor costs a full fibre
and each good anchor costs at most `small` extensions. -/
theorem anchored_count {W : Type} [Fintype W] (b small : ℕ)
    (A : Finset ((Idx → V) × W))
    (anchor : ∀ t ∈ A, G.Anchor t.1)
    (localBound : ∀ K : G.Frame, K.C.card ≤ b →
      ∃ D : Finset W, D.card ≤ small ∧ ∀ u, (K.v,u) ∈ A → u ∈ D) :
    A.card ≤ (G.exceptional b).card * Fintype.card W + small * (Fintype.card V)^4 := by
  let fibre (r : Idx → V) := A.filter fun t => t.1 = r
  have project (r : Idx → V) (D : Finset W) (h : ∀ u, (r,u) ∈ A → u ∈ D) :
      (fibre r).card ≤ D.card := by
    apply card_le_card_of_injOn Prod.snd
    · rintro ⟨r',u⟩ ht
      obtain ⟨ha,e⟩ := mem_filter.mp ht
      change r' = r at e
      subst r'
      exact h _ ha
    intro x hx y hy eq
    exact Prod.ext (((mem_filter.mp hx).2).trans (mem_filter.mp hy).2.symm) eq
  have point (r : Idx → V) : (fibre r).card ≤
      (if r ∈ G.exceptional b then Fintype.card W else 0) + small := by
    split
    next =>
      have cap := project r univ (fun _ _ => mem_univ _)
      rw [card_univ] at cap
      omega
    next good =>
      rw [zero_add]
      by_cases clique : G.Anchor r
      · have someFrame : ∃ K : G.Frame, K.v = r ∧ K.C.card ≤ b := by
          by_contra h
          exact good (G.mem_exceptional.mpr ⟨clique,h⟩)
        obtain ⟨K,rfl,hc⟩ := someFrame
        obtain ⟨D,hd,h⟩ := localBound K hc
        exact (project K.v D h).trans hd
      · have cap := project r ∅ (fun _ h => (clique (anchor _ h)).elim)
        exact cap.trans (show (∅ : Finset W).card ≤ small from Nat.zero_le _)
  have total : ∑ r, (fibre r).card = A.card := by
    simpa [fibre] using sum_fiberwise A Prod.fst (fun _ => 1 : (Idx → V) × W → ℕ)
  rw [← total]
  refine (sum_le_sum (s := univ) (fun r _ => point r)).trans ?_
  rw [sum_add_distrib,← sum_filter]
  simp [Idx,mul_comm small]

theorem five_count (b : ℕ) :
    G.fives.card ≤ (G.exceptional b).card * Fintype.card V + b * (Fintype.card V)^4 := by
  apply G.anchored_count b b G.fives
  · exact fun _ h => (G.mem_fives.mp h).1
  intro K hc
  exact ⟨K.C,hc,fun x h => ban_five K (G.mem_fives.mp h).2⟩

theorem join_count (b : ℕ) :
    G.joins.card ≤ (G.exceptional b).card * (Fintype.card V)^3 +
      3 * b * (Fintype.card V)^6 := by
  have h := G.anchored_count b (3*b*(Fintype.card V)^2) G.joins (fun _ h => (G.mem_joins.mp h).1) (by
    intro K hc
    let D₀ := K.C ×ˢ (univ : Finset V) ×ˢ (univ : Finset V)
    let D₁ := (univ : Finset V) ×ˢ K.C ×ˢ (univ : Finset V)
    let D₂ := (univ : Finset V) ×ˢ (univ : Finset V) ×ˢ K.C
    refine ⟨D₀ ∪ D₁ ∪ D₂,?_,?_⟩
    · calc
        _ ≤ D₀.card + D₁.card + D₂.card :=
          (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
        _ = 3*K.C.card*(Fintype.card V)^2 := by
          simp only [D₀,D₁,D₂,card_product,card_univ]
          ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hc)
    · rintro ⟨x,z,y⟩ ht
      have loc := ban_join K (G.mem_joins.mp ht)
      simpa [D₀,D₁,D₂,or_assoc] using loc)
  rw [Fintype.card_prod,Fintype.card_prod] at h
  convert h using 1
  ring

end Erdos917.Critical

module

public import Critical

/-! A fixed good four-clique. The inputs are the two local conclusions of
Lemma 5, on top of the original edge-critical graph. Labels use 0,1,2,3. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

abbrev Idx := Fin 4

variable {V : Type} [Fintype V]

/-- `C` includes the roots. No colour, witness, contact count or price data. -/
structure Frame (G : Critical V) where
  v : Idx → V
  C : Finset V
  clique : ∀ ⦃i j⦄, i ≠ j → G.adj (v i) (v j)
  root : ∀ i, v i ∈ C
  many : ∀ j, 20 ≤ #{x | x ∉ C ∧ G.adj x (v j)}
  joint : ∀ ⦃j x y⦄, x ∉ C → G.adj x (v j) → y ∉ C → G.adj y (v j) → x ≠ y →
    ∃ t, (∀ i, t ≠ v i) ∧ G.adj x t ∧ G.adj y t ∧ ∀ i, i ≠ j → G.adj t (v i)

namespace Frame

variable {G : Critical V} (K : Frame G) {x y z w : V} {i j k : Idx}

@[expose] def S (x : V) : Finset Idx := univ.filter fun i => ¬G.adj x (K.v i)
@[expose] def Y (i : Idx) : Finset V := univ.filter fun x => x ∉ K.C ∧ K.S x = {i}
@[expose] def T (z : V) : Finset Idx :=
  (K.S z).filter fun i => ∃ y ∈ K.Y i, G.adj z y
@[expose] def Pivot (x : V) (j : Idx) : Prop := x ∉ K.C ∧ G.adj x (K.v j)

theorem other (hx : x ∉ K.C) (i : Idx) : x ≠ K.v i := by
  rintro rfl
  exact hx (K.root i)

theorem memS : i ∈ K.S x ↔ ¬G.adj x (K.v i) := by simp [S]
theorem sees : i ∉ K.S x ↔ G.adj x (K.v i) := by simp [K.memS]
theorem memY : x ∈ K.Y i ↔ x ∉ K.C ∧ K.S x = {i} := by simp [Y]
theorem memT : i ∈ K.T z ↔ i ∈ K.S z ∧ ∃ y ∈ K.Y i, G.adj z y := mem_filter
theorem touch_sub (z : V) : K.T z ⊆ K.S z := filter_subset _ _

theorem four (s : Finset Idx) : s.card ≤ 4 := by
  simpa [Idx] using card_le_univ s

theorem pivotY (hy : y ∈ K.Y i) (h : i ≠ j) : K.Pivot y j := by
  refine ⟨(K.memY.mp hy).1,K.sees.mp ?_⟩
  rw [(K.memY.mp hy).2, mem_singleton]
  exact h.symm

theorem fresh (j : Idx) (A : Finset V) (ha : A.card < 20) :
    ∃ x, K.Pivot x j ∧ x ∉ A := by
  by_contra! h
  have sub : (univ.filter fun x => x ∉ K.C ∧ G.adj x (K.v j)) ⊆ A := by
    intro x hx
    have hh := (mem_filter.mp hx).2
    exact h x hh
  exact (not_lt.mpr ((K.many j).trans (card_le_card sub))) ha

/-- Fix one colouring for each deletion. Off-domain defaults are immaterial. -/
@[expose] def paint (x : V) (j : Idx) : V → Color :=
  if h : G.adj x (K.v j) then (G.delete h).choose else fun _ => 0

theorem proper (hx : K.Pivot x j) : G.Good x (K.v j) (K.paint x j) := by
  unfold paint
  rw [dite_eq_left hx.2]
  exact @(G.delete hx.2).choose_spec

theorem distinct (hx : K.Pivot x j) : Function.Injective (K.paint x j ∘ K.v) := by
  intro i l eq
  by_contra ne
  rcases K.proper hx (K.clique ne) eq with h|h
  · exact K.other hx.1 i h.1.symm
  · exact K.other hx.1 l h.2.symm

/-- The extra common neighbour sees four distinct colours. Every other
eligible vertex at this pivot must therefore use a missing root colour. -/
theorem palette (hx : K.Pivot x j) (hy : K.Pivot y j) (hne : y ≠ x) :
    ∃ i ∈ K.S y, K.paint x j y = K.paint x j (K.v i) := by
  let f := K.paint x j
  have h : G.Good x (K.v j) f := K.proper hx
  obtain ⟨t,ht,xt,yt,ht'⟩ := K.joint hx.1 hx.2 hy.1 hy.2 hne.symm
  have tx := (G.adjacent_diff xt).symm
  let A := univ.image (f ∘ K.v)
  have size : A.card = 4 := by
    unfold A
    rw [card_image_of_injective _ (K.distinct hx)]
    simp [Idx]
  have no : f t ∉ A := by
    intro htA
    obtain ⟨i,_,e⟩ := mem_image.mp htA
    change f (K.v i) = f t at e
    by_cases hij : i = j
    · subst i
      exact Good.diff G h (G.symm xt) tx (ht j) (e.symm.trans (Good.common G h).symm)
    · exact Good.diff G h (ht' i hij) tx (ht j) e.symm
  have yt' := Good.diff G h yt hne (K.other hy.1 j)
  have yes : f y ∈ A := by
    by_contra hn
    have miss : f y ∉ insert (f t) A := by simp [yt',hn]
    have bound := card_le_univ (insert (f y) (insert (f t) A))
    rw [card_insert_of_notMem miss,card_insert_of_notMem no,size] at bound
    simp [Color] at bound
  obtain ⟨i,_,e⟩ := mem_image.mp yes
  exact ⟨i,K.memS.mpr (fun adj => Good.diff G h adj hne (K.other hy.1 j) e.symm),e.symm⟩

theorem singleton_colour (hx : K.Pivot x j) (hy : y ∈ K.Y i) (hij : i ≠ j) (hne : y ≠ x) :
    K.paint x j y = K.paint x j (K.v i) := by
  obtain ⟨k,hk,h⟩ := K.palette hx (K.pivotY hy hij) hne
  rw [(K.memY.mp hy).2,mem_singleton] at hk
  exact hk ▸ h

/-- The same fixed witness choices are used for both injections. -/
@[expose] def spot (x : V) (j i : Idx) : V :=
  if h : K.Pivot x j then (Good.witness G (K.proper h) (K.paint x j (K.v i))).choose
  else x

theorem witness (hx : K.Pivot x j) (hi : i ∈ K.S x) :
    G.adj x (K.spot x j i) ∧ K.paint x j (K.spot x j i) = K.paint x j (K.v i) ∧
    (∀ l, K.spot x j i ≠ K.v l) ∧ i ∈ K.S (K.spot x j i) := by
  have spec : G.adj x (K.spot x j i) ∧ K.paint x j (K.spot x j i) = K.paint x j (K.v i) := by
    unfold spot
    rw [dite_eq_left hx]
    exact (Good.witness G (K.proper hx) (K.paint x j (K.v i))).choose_spec
  have far : ∀ l, K.spot x j i ≠ K.v l := by
    intro l eq
    have same : l = i := K.distinct hx ((congrArg (K.paint x j) eq.symm).trans spec.2)
    subst l
    exact K.memS.mp hi (eq ▸ spec.1)
  exact ⟨spec.1,spec.2,far,K.memS.mpr fun e =>
    Good.diff G (K.proper hx) e (G.adjacent_diff spec.1).symm (far j) spec.2⟩

/-- In particular, if this witness sees a singleton of label `i` then that
singleton is precisely the endpoint of the deleted edge. -/
theorem witness_unique (hx : K.Pivot x j) (hi : i ∈ K.S x)
    (hy : y ∈ K.Y i) (e : G.adj (K.spot x j i) y) : y = x := by
  by_contra ne
  have hij : i ≠ j := fun he => K.sees.mpr hx.2 (he ▸ hi)
  have wy := K.singleton_colour hx hy hij ne
  have spec := K.witness hx hi
  exact Good.diff G (K.proper hx) e (G.adjacent_diff spec.1).symm (spec.2.2.1 j)
    (spec.2.1.trans wy.symm)


/-- Pick one actual singleton neighbour for each original touch. -/
@[expose] def tip (z : V) (i : Idx) : V :=
  if h : i ∈ K.T z then (K.memT.mp h).2.choose else z

theorem tip_spec (ht : i ∈ K.T z) : K.tip z i ∈ K.Y i ∧ G.adj z (K.tip z i) := by
  unfold tip
  rw [dite_eq_left ht]
  exact (K.memT.mp ht).2.choose_spec

@[expose] def avoidOne (z : V) : Finset V := insert z ((K.T z).image (K.tip z))

theorem avoid_size (z : V) : (K.avoidOne z).card ≤ (K.T z).card + 1 :=
  (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1)

theorem avoid_self (z : V) : z ∈ K.avoidOne z := mem_insert_self _ _

/-- After avoiding a vertex and its selected contacts, the surviving root
colour is indexed by a missing and untouched position. -/
theorem available (hx : K.Pivot x j) (hz : z ∉ K.C) (hj : j ∉ K.S z)
    (safe : x ∉ K.avoidOne z) :
    ∃ i ∈ K.S z \ K.T z, K.paint x j z = K.paint x j (K.v i) := by
  have ne : z ≠ x := fun e => safe (e ▸ K.avoid_self z)
  obtain ⟨i,hi,eq⟩ := K.palette hx ⟨hz,K.sees.mp hj⟩ ne
  refine ⟨i,mem_sdiff.mpr ⟨hi,?_⟩,eq⟩
  intro ht
  have tip := K.tip_spec ht
  have nd : K.tip z i ≠ x :=
    fun e => safe (mem_insert_of_mem (mem_image.mpr ⟨i,ht,e⟩))
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  exact Good.diff G (K.proper hx) tip.2 ne (K.other hz j)
    (eq.trans (K.singleton_colour hx tip.1 hij nd).symm)

theorem exists_pivot (s : Finset Idx) (hs : s.card < 4) : ∃ j, j ∉ s := by
  by_contra! h
  have bound := card_le_card (show univ ⊆ s from fun i _ => h i)
  simp [Idx] at bound
  omega

theorem short (hz : z ∉ K.C) (hs : (K.S z).card < 4) :
    (K.T z).card < (K.S z).card := by
  obtain ⟨j,hj⟩ := exists_pivot _ hs
  have cost := K.avoid_size z
  have size := four (K.T z)
  obtain ⟨x,hx,safe⟩ := K.fresh j (K.avoidOne z) (by omega)
  obtain ⟨i,hi,_⟩ := K.available hx hz hj safe
  have pos := card_pos.mpr (show (K.S z \ K.T z).Nonempty from ⟨i,hi⟩)
  have eq := card_sdiff_add_card_eq_card (K.touch_sub z)
  omega

theorem nonzero (hz : z ∉ K.C) : 0 < (K.S z).card := by
  by_cases h : (K.S z).card < 4
  · exact Nat.lt_of_le_of_lt (Nat.zero_le _) (K.short hz h)
  · omega

theorem contact_size (hz : z ∉ K.C) (ht : i ∈ K.T z) : 2 ≤ (K.S z).card := by
  have pos := card_pos.mpr (show (K.T z).Nonempty from ⟨i,ht⟩)
  by_cases h : (K.S z).card < 4
  · have := K.short hz h
    omega
  · omega

theorem independent (i : Idx) : G.Independent (K.Y i) := by
  intro x hx y hy e
  obtain ⟨h,s⟩ := K.memY.mp hx
  have hit : i ∈ K.T x := K.memT.mpr ⟨by simp [s],y,hy,e⟩
  have bound := K.contact_size h hit
  simp [s] at bound

end Frame
end Erdos917.Critical

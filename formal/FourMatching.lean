module

public import FourSparse

/-! The local matching in Lemma 5. We match two copies of the neighbourhood. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

namespace Packing

abbrev Triple (V : Type) := V × V × V

variable {V : Type} (G : Critical V) {t : Triple V} {v x y : V}

@[expose] def Face (t : Triple V) (w : V) : Prop :=
  G.adj w t.1 ∧ G.adj w t.2.1 ∧ G.adj w t.2.2

/-- `v` is the only common neighbour of `x,y` in the face. -/
@[expose] def Lone (t : Triple V) (v x y : V) : Prop :=
  G.adj x v ∧ G.adj y v ∧ Face G t v ∧
    ∀ w, G.adj x w → G.adj y w → Face G t w → w = v

@[expose] def left (u : Triple V) : V × V := (u.1,u.2.1)
@[expose] def right (u : Triple V) : V × V := (u.1,u.2.2)

/-- At each `v` no left endpoint and no right endpoint repeats.
A vertex may occur on both sides, which is harmless when taking the union. -/
@[expose] def Pack (t : Triple V) (F : Finset (Triple V)) : Prop :=
  (∀ a ∈ F, Lone G t a.1 a.2.1 a.2.2) ∧ Set.InjOn (left (V := V)) ↑F ∧
  Set.InjOn (right (V := V)) ↑F

@[expose] def fibre (F : Finset (Triple V)) (v : V) : Finset (Triple V) :=
  F.filter fun a => a.1 = v

@[expose] def endpoints (F : Finset (Triple V)) (v : V) : Finset V :=
  (fibre F v).image (fun a => a.2.1) ∪ (fibre F v).image (fun a => a.2.2)

variable {F : Finset (Triple V)}

theorem left_end (h : (v,x,y) ∈ F) : x ∈ endpoints F v :=
  mem_union.mpr (.inl (mem_image.mpr ⟨_,mem_filter.mpr ⟨h,rfl⟩,rfl⟩))

theorem right_end (h : (v,x,y) ∈ F) : y ∈ endpoints F v :=
  mem_union.mpr (.inr (mem_image.mpr ⟨_,mem_filter.mpr ⟨h,rfl⟩,rfl⟩))

theorem extend (h : Pack G t F) (e : Lone G t v x y)
    (hx : x ∉ endpoints F v) (hy : y ∉ endpoints F v) : Pack G t (insert (v,x,y) F) := by
  have fresh : (v,x,y) ∉ (↑F : Set (Triple V)) := fun a => hx (left_end a)
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|a
    · exact e
    · exact h.1 _ a
  · rw [coe_insert,Set.injOn_insert fresh]
    refine ⟨h.2.1,?_⟩
    rintro ⟨⟨u,b,c⟩,ha,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact hx (left_end ha)
  · rw [coe_insert,Set.injOn_insert fresh]
    refine ⟨h.2.2,?_⟩
    rintro ⟨⟨u,b,c⟩,ha,eq⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact hy (right_end ha)

variable [Fintype V]

theorem maximum (t : Triple V) :
    ∃ F, Pack G t F ∧ ∀ H, Pack G t H → H.card ≤ F.card := by
  let s := univ.filter (Pack G t)
  have he : ∅ ∈ s := mem_filter.mpr ⟨mem_univ _,by simp [Pack]⟩
  obtain ⟨F,hF,m⟩ := exists_max_image s Finset.card ⟨∅,he⟩
  exact ⟨F,(mem_filter.mp hF).2,fun H hH => m H (mem_filter.mpr ⟨mem_univ _,hH⟩)⟩

@[expose] def family (t : Triple V) := (maximum G t).choose

theorem packed (t : Triple V) : Pack G t (family G t) := (maximum G t).choose_spec.1

theorem alternate (hv : Face G t v) (ex : G.adj x v) (ey : G.adj y v)
    (hx : x ∉ endpoints (family G t) v) (hy : y ∉ endpoints (family G t) v) :
    ∃ w, G.adj x w ∧ G.adj y w ∧ Face G t w ∧ w ≠ v := by
  by_contra! h
  have e : Lone G t v x y := ⟨ex,ey,hv,h⟩
  have ext := extend G (packed G t) e hx hy
  have small : (insert (v,x,y) (family G t)).card ≤ (family G t).card :=
    (maximum G t).choose_spec.2 _ ext
  have out : (v,x,y) ∉ family G t := fun a => hx (left_end a)
  rw [card_insert_of_notMem out] at small
  omega

theorem ends_total (F : Finset (Triple V)) :
    ∑ v, (endpoints F v).card ≤ 2 * F.card := by
  have sum : ∑ v, (fibre F v).card = F.card := by
    simpa [fibre] using sum_fiberwise F Prod.fst (fun _ => 1 : Triple V → ℕ)
  calc
    _ ≤ ∑ v, ((fibre F v).card + (fibre F v).card) :=
      sum_le_sum fun _ _ => (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)
    _ = _ := by rw [sum_add_distrib,sum,two_mul]

end Packing
end Erdos917.Critical

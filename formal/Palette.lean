module

public import Half

/-! A palette of size three and the resulting diagonal rectangles. -/
public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical
variable {V : Type} (G : Critical V) {a b c : V}
variable {U W A B : Finset V} {f : V → Color} {S : Finset Color}

@[expose] def slot (U : Finset V) (f : V → Color) (i : Color) : Finset V :=
  U.filter fun x => f x = i

structure Palette (G : Critical V) (U W : Finset V) (f : V → Color) (S : Finset Color) : Prop where
  three : S.card = 3
  home : ∀ x ∈ U ∪ W, f x ∈ S
  good : ∀ x ∈ U ∪ W, ∀ y ∈ U ∪ W, G.adj x y → f x ≠ f y

theorem palette [Fintype V] (tri : G.Triangle a b c)
    (su : U ⊆ G.Y a b c) (sw : W ⊆ G.Y b a c) :
    ∃ f S, G.Palette U W f S := by
  obtain ⟨f,h⟩ := G.delete tri.1
  have good : G.Good a b f := @h
  have ca := (G.adjacent_diff tri.2.1).symm
  have cb := (G.adjacent_diff tri.2.2).symm
  have fc := Good.diff G good (G.symm tri.2.1) ca cb
  let S := (Finset.univ.erase (f a)).erase (f c)
  have outs : ∀ x ∈ U ∪ W, x ≠ a ∧ x ≠ b ∧ f x ∈ S := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · obtain ⟨⟨xa,xb,_,_⟩,eb,ec⟩ := G.memY (su hx)
      have ne := Good.diff G good eb xa xb
      rw [← Good.common G good] at ne
      exact ⟨xa,xb,mem_erase.mpr ⟨Good.diff G good ec xa xb,mem_erase.mpr ⟨ne,mem_univ _⟩⟩⟩
    obtain ⟨⟨xb,xa,_,_⟩,ea,ec⟩ := G.memY (sw hx)
    exact ⟨xa,xb,mem_erase.mpr ⟨Good.diff G good ec xa xb,
      mem_erase.mpr ⟨Good.diff G good ea xa xb,mem_univ _⟩⟩⟩
  refine ⟨f,S,?_,fun x hx => (outs x hx).2.2,?_⟩
  · have hc : f c ∈ Finset.univ.erase (f a) := mem_erase.mpr ⟨fc,mem_univ _⟩
    unfold S
    rw [card_erase_of_mem hc,card_erase_of_mem (mem_univ _)]
    simp [Color]
  intro x hx y _ e
  exact Good.diff G good e (outs x hx).1 (outs x hx).2.1

theorem Palette.rev (p : G.Palette U W f S) : G.Palette W U f S := by
  exact ⟨p.three, by rw [union_comm]; exact p.home, by rw [union_comm]; exact p.good⟩

theorem slot_sub (U : Finset V) (f : V → Color) (i : Color) : slot U f i ⊆ U :=
  filter_subset _ _

theorem slot_diff {i j : Color} (ne : i ≠ j) (U : Finset V) (f : V → Color) :
    slot U f i ⊆ U \ slot U f j := by
  intro x hx
  obtain ⟨hu,hi⟩ := mem_filter.mp hx
  exact mem_sdiff.mpr ⟨hu,fun h => ne (hi.symm.trans (mem_filter.mp h).2)⟩

theorem Palette.independent (p : G.Palette U W f S) (i : Color) :
    G.Independent (slot U f i) := by
  intro x hx y hy e
  obtain ⟨xu,xi⟩ := mem_filter.mp hx
  obtain ⟨yu,yi⟩ := mem_filter.mp hy
  exact p.good x (mem_union_left _ xu) y (mem_union_left _ yu) e (xi.trans yi.symm)

theorem Palette.rectangle (p : G.Palette U W f S) (i : Color) :
    G.miss (slot U f i) (slot W f i) = (slot U f i).card * (slot W f i).card := by
  rw [G.miss_sum]
  apply sum_const_nat
  intro x hx
  unfold defect
  congr 1
  apply filter_eq_self.mpr
  intro y hy
  obtain ⟨xu,xi⟩ := mem_filter.mp hx
  obtain ⟨yw,yi⟩ := mem_filter.mp hy
  exact fun e => p.good x (mem_union_left _ xu) y (mem_union_right _ yw) e (xi.trans yi.symm)

theorem miss_mono (ha : A ⊆ U) (hb : B ⊆ W) : G.miss A B ≤ G.miss U W := by
  have h := G.miss_split ha W
  have g := G.miss_split hb A
  rw [G.miss_symm B A,G.miss_symm W A] at g
  omega

theorem Palette.sum_slot (p : G.Palette U W f S) (g : V → ℕ) :
    (∑ i ∈ S, ∑ r ∈ slot U f i, g r) = ∑ r ∈ U, g r := by
  simp only [slot,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro r hr
  have h := p.home r (mem_union_left _ hr)
  simp [h]

theorem Palette.cards (p : G.Palette U W f S) :
    (∑ i ∈ S, (slot U f i).card) = U.card := by
  simpa using p.sum_slot G (fun _ => 1)

theorem Palette.diagonal (p : G.Palette U W f S) :
    (∑ i ∈ S, (slot U f i).card * (slot W f i).card) ≤ G.miss U W := by
  rw [G.miss_sum,← p.sum_slot G (G.defect W)]
  refine sum_le_sum fun i _ => ?_
  rw [← p.rectangle G i,← G.miss_sum]
  exact G.miss_mono (Subset.refl _) (slot_sub _ _ _)

end Erdos917.Critical

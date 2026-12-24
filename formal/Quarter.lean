module

public import Totals

/-! Exact quarter bound at every triangle. -/
public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical
variable {V : Type} (G : Critical V) {a b c : V}
variable {U W : Finset V} {f : V → Color} {S : Finset Color}

theorem Palette.balanced (p : G.Palette U W f S) {X Y : ℕ}
    (hw : W.card ≤ Y)
    (h : ∀ i ∈ S, 2*(slot U f i).card ≤ X)
    (g : ∀ i ∈ S, 2*(slot W f i).card ≤ Y) :
    (2*U.card-X)*(2*W.card-Y) ≤ 4*G.miss U W := by
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun x => (slot U f x).card)
    (card_pos.mp (by rw [p.three]; decide))
  obtain ⟨j,k,ij,ik,jk,hs⟩ := two_left p.three hi
  have hj : j ∈ S := by rw [hs]; simp
  have hk : k ∈ S := by rw [hs]; simp
  have hj' := hmin j hj
  have hk' := hmin k hk
  have hu' := p.total G ij ik jk hs
  have hw' := (p.rev G).total G ij ik jk hs
  have diag := p.diagonal G
  rw [hs] at diag
  simp only [sum_insert,mem_insert,mem_singleton,ij,ik,jk,not_false_eq_true,
    or_self,sum_singleton,← add_assoc] at diag
  have x := h k hk
  have y := h j hj
  have z := g i hi
  refine le_trans ?_ (Nat.mul_le_mul_left 4 diag)
  exact Totals.light hj' hk' (by omega) (by omega) (by omega) (by omega)

variable [Fintype V]

theorem single_large (tri : G.Triangle a b c)
    (su : U ⊆ G.Y a b c) (sw : W ⊆ G.Y b a c) (p : G.Palette U W f S)
    (i : Color) (hi : i ∈ S)
    (big : (G.X b a c).card ≤ 2*(slot W f i).card)
    (small : ∀ j ∈ S, 2*(slot U f j).card ≤ (G.X a b c).card) :
    (2*U.card-(G.X a b c).card)*(2*W.card-(G.X b a c).card) ≤
      4*G.miss U W := by
  obtain ⟨j,k,ij,ik,jk,hs⟩ := two_left p.three hi
  have y := small j (by rw [hs]; simp)
  have z := small k (by rw [hs]; simp)
  have hu := p.total G ij ik jk hs
  have hw := (p.rev G).total G ij ik jk hs
  have hw' := card_le_card (show W ⊆ G.X b a c from sw.trans (filter_subset _ _))
  have sp := G.miss_right (slot_sub W f i) U
  have ray := G.stripe tri su sw p i big (empty_subset _) (by
    intro x h
    exact (notMem_empty x h).elim)
  have bound : (2*U.card-(G.X a b c).card)*(2*(slot W f i).card-(G.X b a c).card)
      + 2*(slot U f i).card*(G.X b a c).card ≤ 4 * G.miss U (slot W f i) := by omega
  have sums := p.others G ij ik jk hs
  exact Totals.single (v := (slot W f j).card) (w := (slot W f k).card)
    (y := (slot U f j).card) (z := (slot U f k).card)
    (by omega) (by omega) (by omega) (by omega) bound (by omega)

theorem both_large (tri : G.Triangle a b c)
    (su : U ⊆ G.Y a b c) (sw : W ⊆ G.Y b a c) (p : G.Palette U W f S)
    (i j : Color) (hi : i ∈ S) (hj : j ∈ S)
    (x : (G.X a b c).card ≤ 2*(slot U f i).card)
    (y : (G.X b a c).card ≤ 2*(slot W f j).card) :
    (2*U.card-(G.X a b c).card)*(2*W.card-(G.X b a c).card) ≤
      4*G.miss U W := by
  have lu := card_le_card (show U ⊆ G.X a b c from su.trans (filter_subset _ _))
  have lw := card_le_card (show W ⊆ G.X b a c from sw.trans (filter_subset _ _))
  by_cases ij : i = j
  · subst j
    have e := G.miss_mono (slot_sub U f i) (slot_sub W f i)
    rw [p.rectangle G i] at e
    have f₁ : 2*U.card-(G.X a b c).card ≤ 2*(slot U f i).card := by omega
    have f₂ : 2*W.card-(G.X b a c).card ≤ 2*(slot W f i).card := by omega
    nlinarith only [Nat.mul_le_mul f₁ f₂,e]
  obtain ⟨k,ik,jk,hs⟩ := last_colour p.three hi hj ij
  have hu := p.total G ij ik jk hs
  have hw := (p.rev G).total G ij ik jk hs
  have rev : G.Triangle b a c := ⟨G.symm tri.1,tri.2.2,tri.2.1⟩
  have row := G.stripe tri su sw p j y (slot_diff ij U f) (p.independent G i)
  have col := G.stripe rev sw su (p.rev G) i x (slot_diff (Ne.symm ij) W f)
    ((p.rev G).independent G j)
  rw [G.miss_symm (slot W f j) (slot U f i),G.miss_symm W (slot U f i)] at col
  have square := G.miss_square (slot_sub U f i) (slot_sub W f j)
  have extra := G.miss_mono (slot_diff ik.symm U f) (slot_diff jk.symm W f)
  rw [p.rectangle G k] at extra
  exact Totals.double (z := (slot U f k).card) (w := (slot W f k).card)
    (by omega) (by omega) (by omega) (by omega) row col (by omega)

/-- A finite inequality for arbitrary subsets on the two sides. -/
theorem quarter (tri : G.Triangle a b c)
    (su : U ⊆ G.Y a b c) (sw : W ⊆ G.Y b a c) :
    (2*U.card-(G.X a b c).card)*(2*W.card-(G.X b a c).card) ≤
      4*G.miss U W := by
  obtain ⟨f,S,p⟩ := G.palette tri su sw
  by_cases h : ∀ i ∈ S, 2*(slot U f i).card ≤ (G.X a b c).card
  · by_cases g : ∀ j ∈ S, 2*(slot W f j).card ≤ (G.X b a c).card
    · exact p.balanced G (card_le_card (sw.trans (filter_subset _ _))) h g
    simp only [not_forall,not_le] at g
    obtain ⟨j,hj,big⟩ := g
    exact G.single_large tri su sw p j hj big.le h
  simp only [not_forall,not_le] at h
  obtain ⟨i,hi,big⟩ := h
  by_cases g : ∀ j ∈ S, 2*(slot W f j).card ≤ (G.X b a c).card
  · have rev : G.Triangle b a c := ⟨G.symm tri.1,tri.2.2,tri.2.1⟩
    rw [Nat.mul_comm,G.miss_symm U W]
    exact G.single_large rev sw su (p.rev G) i hi big.le g
  simp only [not_forall,not_le] at g
  obtain ⟨j,hj,larger⟩ := g
  exact G.both_large tri su sw p i j hi hj big.le larger.le

theorem triangle_bound (tri : G.Triangle a b c) :
    (2*(G.Y a b c).card-(G.X a b c).card)*(2*(G.Y b a c).card-(G.X b a c).card)
      ≤ 4*G.miss (G.Y a b c) (G.Y b a c) :=
  G.quarter tri (Subset.refl _) (Subset.refl _)

end Erdos917.Critical

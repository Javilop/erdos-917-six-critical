module

public import Palette

/-! Localizing the two-set bound at a large colour class. -/
public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical
variable {V : Type} (G : Critical V) {a b c : V}
variable {U W A B : Finset V} {f : V → Color} {S : Finset Color}

theorem miss_right (hb : B ⊆ W) (U : Finset V) :
    G.miss U (W \ B) + G.miss U B = G.miss U W := by
  rw [G.miss_symm U (W \ B),G.miss_symm U B,G.miss_symm U W]
  exact G.miss_split hb U

theorem miss_square (ha : A ⊆ U) (hb : B ⊆ W) :
    G.miss U B + G.miss A W + G.miss (U \ A) (W \ B) =
      G.miss U W + G.miss A B := by
  have x := G.miss_right hb U
  have y := G.miss_right hb A
  have z := G.miss_split ha (W \ B)
  omega

theorem Palette.off_diagonal (p : G.Palette U W f S)
    {i j : Color} (ne : i ≠ j) :
    (slot U f i).card * (slot W f i).card ≤
    G.miss (slot U f i) (W \ slot W f j) := by
  rw [← p.rectangle G i]
  exact G.miss_mono (Subset.refl _) (slot_diff ne W f)

theorem Palette.total (p : G.Palette U W f S)
    {i j k : Color} (ne : i ≠ j) (nf : i ≠ k) (ng : j ≠ k)
    (hs : S = {i,j,k}) :
    (slot U f i).card + (slot U f j).card + (slot U f k).card = U.card := by
  have h := p.cards G
  rw [hs] at h
  simpa [ne,nf,ng,add_assoc] using h

theorem Palette.others (p : G.Palette U W f S)
    {i j k : Color} (ne : i ≠ j) (nf : i ≠ k) (ng : j ≠ k)
    (hs : S = {i,j,k}) :
    (slot U f j).card * (slot W f j).card +
      (slot U f k).card * (slot W f k).card ≤ G.miss U (W \ slot W f i) := by
  let T := W \ slot W f i
  have h := p.sum_slot G (G.defect T)
  rw [← G.miss_sum,hs] at h
  simp only [sum_insert,mem_insert,mem_singleton,ne,nf,ng,not_false_eq_true,
    or_self,sum_singleton,← G.miss_sum] at h
  change _ ≤ G.miss U T
  have e := p.off_diagonal G ne.symm
  have e' := p.off_diagonal G nf.symm
  change _ ≤ G.miss (slot U f j) T at e
  change _ ≤ G.miss (slot U f k) T at e'
  omega

theorem two_left {S : Finset Color} (h : S.card=3) {i : Color} (hi : i ∈ S) :
    ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ S = {i,j,k} := by
  have h' : (S.erase i).card=2 := by rw [card_erase_of_mem hi,h]
  obtain ⟨j,k,ne,e⟩ := card_eq_two.mp h'
  have ig : i ∉ ({j,k} : Finset Color) := e ▸ notMem_erase i S
  simp only [mem_insert,mem_singleton,not_or] at ig
  exact ⟨j,k,ig.1,ig.2,ne,by rw [← e,insert_erase hi]⟩

theorem last_colour {S : Finset Color} (h : S.card=3) {i j : Color}
    (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j) :
    ∃ k, i ≠ k ∧ j ≠ k ∧ S = {i,j,k} := by
  obtain ⟨u,v,iu,iv,uv,e⟩ := two_left h hi
  rw [e] at hj
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with ji|rfl|rfl
  · exact (ne ji.symm).elim
  · exact ⟨v,iv,uv,e⟩
  · exact ⟨u,iu,uv.symm,by rw [e]; ext x; simp [or_comm]⟩

variable [Fintype V]

theorem stripe (tri : G.Triangle a b c)
    (su : U ⊆ G.Y a b c) (sw : W ⊆ G.Y b a c) (p : G.Palette U W f S)
    (i : Color) (big : (G.X b a c).card ≤ 2 * (slot W f i).card)
    (sa : A ⊆ U \ slot U f i) (ia : G.Independent A) :
    (2 * U.card - (G.X a b c).card) * (2 * (slot W f i).card - (G.X b a c).card)
      + 2 * G.miss A (slot W f i) + 2 * (slot U f i).card * (G.X b a c).card ≤
      4 * G.miss U (slot W f i) := by
  have h := G.one_side tri ((p.rev G).independent G i) ((slot_sub _ _ _).trans sw)
    ((sdiff_subset (s:=U) (t:=slot U f i)).trans su) sa ia
  have eq := G.miss_split (slot_sub U f i) (slot W f i)
  rw [p.rectangle G i] at eq
  have upper : 2*U.card-(G.X a b c).card ≤
      2*(U \ slot U f i).card-(G.X a b c).card + 2*(slot U f i).card := by
    rw [card_sdiff_of_subset (slot_sub U f i)]
    omega
  have e := Nat.sub_add_cancel big
  have u := Nat.mul_le_mul_right (2*(slot W f i).card-(G.X b a c).card) upper
  have v := congrArg (fun x => (slot U f i).card * x) e
  nlinarith only [h,eq,u,v]

end Erdos917.Critical

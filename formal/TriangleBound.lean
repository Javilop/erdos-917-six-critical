module

public import TriangleSign

/-! The exact finite statement without bundled hypotheses or graph definitions. -/
public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917

theorem direct_bound {V : Type} [Fintype V] (adj : V → V → Prop)
    (sym : ∀ {i j}, adj i j → adj j i)
    (loops : ∀ i, ¬ adj i i)
    (bad : ∀ f : V → Fin 5, ∃ i j, adj i j ∧ f i = f j)
    (del : ∀ {x y}, adj x y → ∃ f : V → Fin 5,
      ∀ {i j}, adj i j → f i = f j → (i=x ∧ j=y) ∨ (i=y ∧ j=x))
    (a b c : V) (ab : adj a b) (ac : adj a c) (bc : adj b c) :
    let X₁ := Finset.univ.filter fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬adj x a
    let X₂ := Finset.univ.filter fun x => x ≠ b ∧ x ≠ a ∧ x ≠ c ∧ ¬adj x b
    let Y₁ := X₁.filter fun x => adj x b ∧ adj x c
    let Y₂ := X₂.filter fun x => adj x a ∧ adj x c
    (2*Y₁.card-X₁.card) * (2*Y₂.card-X₂.card)
      ≤ 4 * (∑ x ∈ Y₁, (Y₂.filter fun y => ¬adj x y).card) := by
  let G : Critical V := ⟨adj,@sym,loops,bad,@del⟩
  have t := G.triangle_bound (a:=a) (b:=b) (c:=c) ⟨ab,ac,bc⟩
  rw [G.miss_sum] at t
  exact t

end Erdos917

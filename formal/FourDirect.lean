module

public import FourScore

/-! The local inequality directly on the original relation and two local assumptions. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917
open Critical

theorem direct_four {V : Type} [Fintype V] (adj : V → V → Prop)
    (sym : ∀ {i j}, adj i j → adj j i)
    (loops : ∀ i, ¬ adj i i)
    (bad : ∀ f : V → Fin 5, ∃ i j, adj i j ∧ f i = f j)
    (del : ∀ {x y}, adj x y → ∃ f : V → Fin 5,
      ∀ {i j}, adj i j → f i = f j → (i=x ∧ j=y) ∨ (i=y ∧ j=x))
    (v : Fin 4 → V) (C : Finset V)
    (clique : ∀ ⦃i j⦄, i ≠ j → adj (v i) (v j))
    (root : ∀ i, v i ∈ C)
    (many : ∀ j, 20 ≤ #{x | x ∉ C ∧ adj x (v j)})
    (joint : ∀ ⦃j x y⦄, x ∉ C → adj x (v j) → y ∉ C → adj y (v j) → x ≠ y →
      ∃ t, (∀ i, t ≠ v i) ∧ adj x t ∧ adj y t ∧ ∀ i, i ≠ j → adj t (v i))
    (r : Row) (sound : r.Sound) :
    let S := fun z => univ.filter fun i => ¬adj z (v i)
    let key := fun z w => 100 * (S z).card + 10 * (S w).card + (S z ∩ S w).card
    (-(270480 * (C.card : ℤ) + 90990) * Fintype.card V ≤
      ∑ z ∈ univ \ C, ∑ w ∈ univ \ C,
        if (S z).card ≤ (S w).card then
          r.c (key z w) - (if adj z w then (r.full (key z w) : ℤ) else 0)
        else 0) := by
  let G : Critical V := ⟨adj,@sym,loops,bad,@del⟩
  let K : G.Frame := ⟨v,C,@clique,root,many,@joint⟩
  have bound := K.precise r sound
  rw [K.delta_eq] at bound
  exact bound

end Erdos917

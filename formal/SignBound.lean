module

public import SignSound
public import FourBound

/-! The two local inequalities, without the finite sign hypotheses. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917
open Critical

theorem direct_four_checked {V : Type} [Fintype V] (adj : V → V → Prop)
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
    (r : Row) :
    let S := fun z => univ.filter fun i => ¬adj z (v i)
    let key := fun z w => 100 * (S z).card + 10 * (S w).card + (S z ∩ S w).card
    (-(270480 * (C.card : ℤ) + 90990) * Fintype.card V ≤
      ∑ z ∈ univ \ C, ∑ w ∈ univ \ C,
        if (S z).card ≤ (S w).card then
          r.c (key z w) - (if adj z w then (r.full (key z w) : ℤ) else 0)
        else 0) :=
  direct_four adj (@sym) loops bad (@del) v C (@clique) root many (@joint) r r.sound

namespace Critical

theorem Frame.precise_checked {V : Type} [Fintype V] {G : Critical V}
    (K : Frame G) (r : Row) :
    -(270480 * (K.C.card : ℤ) + 90990) * Fintype.card V ≤ K.delta r.c r.b r.u :=
  K.precise r r.sound

theorem local_uniform_checked :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ η : ℝ, 0 < η → η < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : Critical (Fin n), ∃ E : Finset (Idx → Fin n),
      (E.card : ℝ) ≤ D * η * (n : ℝ)^4 ∧
      ∀ v ∉ E, G.Anchor v → ∃ K : G.Frame, K.v = v ∧ (K.C.card : ℝ) ≤ 4 * η * n + 4 ∧
        ∀ r : Row,
          -(270480 * (K.C.card : ℤ) + 90990) * n ≤ K.delta r.c r.b r.u := by
  obtain ⟨D,pos,h⟩ := local_uniform
  refine ⟨D,pos,?_⟩
  intro η good small
  obtain ⟨N,bound⟩ := h η good small
  refine ⟨N,?_⟩
  intro n hn G
  obtain ⟨E,exc,regular⟩ := bound n hn G
  refine ⟨E,exc,?_⟩
  intro v hv clique
  obtain ⟨K,e,c,score⟩ := regular v hv clique
  exact ⟨K,e,c,fun r => score r r.sound⟩

end Critical
end Erdos917

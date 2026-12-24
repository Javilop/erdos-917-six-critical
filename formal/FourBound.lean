module

public import FourDirect
public import FourTypical

/-! Uniform consequence for almost all ordered four-cliques. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

/-- A single exceptional set and a single frame per surviving clique
work simultaneously for every row whose finite pair sign is available. -/
theorem local_uniform :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ η : ℝ, 0 < η → η < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : Critical (Fin n), ∃ E : Finset (Idx → Fin n),
      (E.card : ℝ) ≤ D * η * (n : ℝ)^4 ∧
      ∀ v ∉ E, G.Anchor v → ∃ K : G.Frame, K.v = v ∧ (K.C.card : ℝ) ≤ 4 * η * n + 4 ∧
        ∀ r : Row, r.Sound →
          -(270480 * (K.C.card : ℤ) + 90990) * n ≤ K.delta r.c r.b r.u := by
  obtain ⟨D,pos,h⟩ := typical
  refine ⟨D,pos,?_⟩
  intro η good small
  obtain ⟨N,bound⟩ := h η good small
  refine ⟨N,?_⟩
  intro n hn G
  obtain ⟨b,hb,exc⟩ := bound n hn G
  refine ⟨G.exceptional b,exc,?_⟩
  intro v hv clique
  have someFrame : ∃ K : G.Frame, K.v = v ∧ K.C.card ≤ b := by
    by_contra no
    exact hv (G.mem_exceptional.mpr ⟨clique,no⟩)
  obtain ⟨K,e,c⟩ := someFrame
  refine ⟨K,e,(Nat.cast_le.mpr c).trans hb,?_⟩
  intro r sound
  simpa only [Fintype.card_fin] using K.precise r sound

end Erdos917.Critical

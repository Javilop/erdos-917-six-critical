module

public import SevenAverage
public import Mathlib.Data.Fintype.Order

/-! A genuinely finite version of (9). Its input is a symmetric, loopless
relation on seven positions. The second relation passed to the score encodes
coincidences of sampled vertices and is equality on distinct samples. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

abbrev Pattern (m : ℕ) := Fin m → Fin m → Prop
abbrev Score := Pattern 7 → Pattern 7 → ℝ

@[expose] def rootIndex : Idx → Fin 7 := ![0,1,2,3]

@[expose] def rootClique (p : Pattern 7) : Prop :=
  ∀ ⦃i j : Idx⦄, i ≠ j → p (rootIndex i) (rootIndex j)

@[expose] def patternBan (p : Pattern 7) : Prop :=
  (rootClique p ∧ ∀ i, p 4 (rootIndex i)) ∨
    (rootClique p ∧ p 4 0 ∧ p 4 1 ∧ p 4 2 ∧ p 6 0 ∧ p 6 1 ∧ p 6 3 ∧
      p 5 0 ∧ p 5 1 ∧ p 5 4 ∧ p 5 6)

@[expose] def relabel (p : Pattern 7) (σ : Order7) : Pattern 7 :=
  fun i j => p (σ i) (σ j)

@[expose] def patternEdges (p : Pattern 7) : ℝ :=
  ∑ e : Pair7, hit (p e.val.1 e.val.2)

/-- A finite input. The quantifiers here involve no graph of order n.
The score only sees equality of indices and the seven-vertex adjacency relation. -/
@[expose] def VerifiedOnSeven (score : Score) (c : ℝ) : Prop :=
  ∀ p : Pattern 7, (∀ i j, p i j → p j i) → (∀ i, ¬p i i) →
    (∀ σ : Order7, ¬patternBan (relabel p σ)) →
    patternEdges p / 42 +
      (∑ σ : Order7, score (relabel p σ) Eq) / (2 * 100000000000000 * 5040) ≤ c

theorem bounded_score (score : Score) : ∃ M : ℝ, 0 ≤ M ∧ ∀ p q, score p q ≤ M := by
  obtain ⟨B,hB⟩ := Finite.bddAbove_range (Function.uncurry score)
  exact ⟨max 0 B,le_max_left _ _,fun p q =>
    le_trans (hB (Set.mem_range_self (p,q))) (le_max_right _ _)⟩

variable {V : Type} (G : Critical V)

@[expose] def diagram {m : ℕ} (u : Fin m → V) : Pattern m :=
  fun i j => G.adj (u i) (u j)

@[expose] def evaluate (score : Score) (u : Word V) : ℝ :=
  score (G.diagram u) (fun i j => u i = u j)

theorem splitFour_root (u : Word V) (i : Idx) : (splitFour u).1 i = u (rootIndex i) := by
  fin_cases i <;> rfl

theorem diagram_root (u : Word V) : rootClique (G.diagram u) ↔ G.Anchor (splitFour u).1 := by
  unfold rootClique Anchor diagram
  simp only [splitFour_root]

variable [Fintype V]

theorem diagram_ban (u : Word V) : patternBan (G.diagram u) ↔ G.bannedAtStart u := by
  unfold patternBan bannedAtStart
  rw [G.diagram_root,G.mem_fives,G.mem_joins]
  unfold Joins
  simp only [splitFour_root]
  rfl

theorem pattern_test {score : Score} {c : ℝ} (test : VerifiedOnSeven score c) :
    G.FiniteTest (G.evaluate score) c := by
  intro u good
  have inj : Function.Injective u := by
    by_contra h
    exact good (.inl h)
  have he (σ : Order7) :
      G.evaluate score (reorder σ u) = score (relabel (G.diagram u) σ) Eq := by
    have eq : (fun i j => reorder σ u i = reorder σ u j) = Eq := by
      funext i j
      exact propext (inj.comp σ.injective).eq_iff
    rw [evaluate,eq]
    rfl
  have ok (σ : Order7) : ¬ patternBan (relabel (G.diagram u) σ) := by
    intro h
    exact good (.inr ⟨σ,(G.diagram_ban (reorder σ u)).mp h⟩)
  unfold orbitScore
  simp_rw [he]
  exact test (G.diagram u) (fun _ _ => G.symm) (fun _ => G.loopless _) ok

end Erdos917.Critical

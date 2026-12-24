module

public import FourRemoval

/-! Count exceptional ordered roots one position at a time. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

namespace Packing

theorem positions : ∀ j i : Idx, i ≠ j → i = j+1 ∨ i = j+2 ∨ i = j+3 := by decide
theorem different : ∀ j : Idx, j+1 ≠ j ∧ j+2 ≠ j ∧ j+3 ≠ j := by decide

variable {V : Type} (G : Critical V) {r s : Idx → V} {v : V}

/-- Omit the position `j` and read the other positions cyclically. -/
@[expose] def rest (j : Idx) (r : Idx → V) : Triple V := (r (j+1),r (j+2),r (j+3))

theorem face_root (h : G.Anchor r) (j : Idx) : Face G (rest j r) (r j) :=
  ⟨h (different j).1.symm,h (different j).2.1.symm,h (different j).2.2.symm⟩

theorem face_adj (j : Idx) (h : Face G (rest j r) v) (i : Idx) (ne : i ≠ j) : G.adj v (r i) := by
  rcases positions j i ne with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem root_ext (j : Idx) (h : rest j r = rest j s) (e : r j = s j) : r = s := by
  simp only [rest,Prod.mk.injEq] at h
  funext i
  by_cases hi : i = j
  · exact hi.symm ▸ e
  rcases positions j i hi with rfl|rfl|rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

variable [Fintype V]

@[expose] def neighbours (v : V) : Finset V := univ.filter fun x => G.adj x v

@[expose] def crowded (η : ℝ) (j : Idx) : Finset (Idx → V) :=
  univ.filter fun r => r j ∈ heavy G (rest j r) η

@[expose] def low (η : ℝ) (j : Idx) : Finset (Idx → V) :=
  univ.filter fun r => G.Anchor r ∧ ((neighbours G (r j)).card : ℝ) ≤ 5 * η * Fintype.card V

/-- Count a set of ordered roots with a bound on each fibre of the
three-coordinate projection. The fourth coordinate determines the root. -/
theorem slices (A : Finset (Idx → V)) (j : Idx) (cap : ℝ) (pos : 0 ≤ cap)
    (bound : ∀ r ∈ A, ∃ D : Finset V, (D.card : ℝ) ≤ cap ∧
      ∀ s ∈ A, rest j s = rest j r → s j ∈ D) :
    (A.card : ℝ) ≤ (Fintype.card V : ℝ)^3 * cap := by
  let row (t : Triple V) := A.filter fun r => rest j r = t
  have one (t : Triple V) : ((row t).card : ℝ) ≤ cap := by
    rcases (row t).eq_empty_or_nonempty with h|⟨r,hr⟩
    · simpa [h] using pos
    obtain ⟨mem,eq⟩ := mem_filter.mp hr
    obtain ⟨D,hd,all⟩ := bound r mem
    have card : (row t).card ≤ D.card := by
      apply card_le_card_of_injOn (fun s => s j)
      · intro s hs
        exact all s (mem_filter.mp hs).1 ((mem_filter.mp hs).2.trans eq.symm)
      intro s hs u hu e
      exact root_ext j ((mem_filter.mp hs).2.trans (mem_filter.mp hu).2.symm) e
    exact (Nat.cast_le.mpr card).trans hd
  have sum : ∑ t, (row t).card = A.card := by
    simpa [row] using sum_fiberwise A (rest j) (fun _ => 1 : (Idx → V) → ℕ)
  calc
    _ = ∑ t, ((row t).card : ℝ) := by rw [← Nat.cast_sum,sum]
    _ ≤ ∑ _ : Triple V, cap := sum_le_sum (fun t _ => one t)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ]
      simp only [Triple,Fintype.card_prod,Nat.cast_mul]
      ring

theorem crowded_bound {η : ℝ} (pos : 0 < η) (j : Idx)
    (small : ∀ t : Triple V, ((heavy G t η).card : ℝ) ≤ η * Fintype.card V) :
    ((crowded G η j).card : ℝ) ≤ η * (Fintype.card V : ℝ)^4 := by
  have h := slices (crowded G η j) j _ (mul_nonneg pos.le (Nat.cast_nonneg (Fintype.card V))) (by
    intro r _
    refine ⟨heavy G (rest j r) η,small _,?_⟩
    intro s hs eq
    rw [← eq]
    exact (mem_filter.mp hs).2)
  exact h.trans_eq (by ring)

theorem low_bound {η : ℝ} (pos : 0 < η) (j : Idx) :
    ((low G η j).card : ℝ) ≤ 5 * η * (Fintype.card V : ℝ)^4 := by
  let i := j + 1
  have h := slices (low G η j) i (5 * η * Fintype.card V) (by positivity) (by
    intro r hr
    refine ⟨neighbours G (r j),(mem_filter.mp hr).2.2,?_⟩
    intro s hs eq
    have same : s j = r j := by
      have ne : j ≠ i := (different j).1.symm
      simp only [rest,Prod.mk.injEq] at eq
      rcases positions i j ne with e|e|e
      · rw [e]; exact eq.1
      · rw [e]; exact eq.2.1
      · rw [e]; exact eq.2.2
    rw [← same]
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2.1 (different j).1⟩)
  exact h.trans_eq (by ring)

end Packing
end Erdos917.Critical

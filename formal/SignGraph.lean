module

public import SignBound
public import SevenGraph

/-! No Row.Sound hypothesis in either threshold of the seven-vertex reduction. -/

public section
noncomputable section
open Filter
open scoped Classical
namespace Erdos917.Critical

theorem graph_limsup_checked
    (factors : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 153 500) :
    limsup (fun n : ℕ => (maximumSix n : ℝ) / (n : ℝ)^2) atTop ≤ 153 / 500 :=
  graph_limsup Row.B.sound Row.C.sound factors test

theorem strict_limsup_checked
    (factors : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 153 500) :
    limsup (fun n : ℕ => (strictMaximum n : ℝ) / (n : ℝ)^2) atTop ≤ 153 / 500 :=
  strict_limsup Row.B.sound Row.C.sound factors test

theorem data_maximum_checked
    (factors : ∀ i, (dataRaw i).HasLDL)
    (test : IntegerCheck dataRaw 478081446189 1562500000000) :
    limsup (fun n : ℕ => (f6 n : ℝ) / (n : ℝ)^2) atTop ≤ 478081446189 / 1562500000000 ∧
    ∀ᶠ n : ℕ in atTop, 500 * f6 n < 153 * n^2 :=
  data_maximum Row.B.sound Row.C.sound factors test

/-- State the exact-maximum consequence on Mathlib's edge set itself. -/
theorem graph_maximum_checked
    (factors : ∀ i, (dataRaw i).HasLDL)
    (test : IntegerCheck dataRaw 478081446189 1562500000000) :
    limsup (fun n : ℕ => (maximumSix n : ℝ) / (n : ℝ)^2) atTop ≤
      478081446189 / 1562500000000 ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n), Six H →
      500 * H.edgeSet.ncard < 153 * n^2 := by
  obtain ⟨hl,he⟩ := data_maximum_checked factors test
  refine ⟨by simpa only [maximum_eq] using hl,?_⟩
  filter_upwards [he] with n hn
  intro H h
  have b : H.edgeSet.ncard ≤ f6 n := by
    apply le_csSup (attainable_bounded n)
    rw [attainable_eq]
    exact ⟨H,h,rfl⟩
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 500 b) hn

end Erdos917.Critical

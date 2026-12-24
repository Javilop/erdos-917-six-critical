module

public import FourBan
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Uniform epsilon version of Corollary 7, conditional on the typicality estimate of Lemma 5. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

/-- The quantitative conclusion of Lemma 5. The same constant works for
all `η`. The threshold may depend on `η`. Only cliques lacking any admissible
local frame of the given size are exceptional. -/
@[expose] def Typical : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ η : ℝ, 0 < η → η < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ G : Critical (Fin n), ∃ b : ℕ, (b : ℝ) ≤ 4 * η * n + 4 ∧
      ((G.exceptional b).card : ℝ) ≤ D * η * (n : ℝ)^4

/-- A common choice of `η` and threshold works for both powers even if
there are no critical graphs at some orders. -/
theorem sparse (typ : Typical) (ε : ℝ) (eps : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : Critical (Fin n),
      (G.fives.card : ℝ) ≤ ε * (n : ℝ)^5 ∧ (G.joins.card : ℝ) ≤ ε * (n : ℝ)^7 := by
  obtain ⟨D,d,typical⟩ := typ
  let η := min (1/2 : ℝ) (ε / (2 * (D + 12)))
  have den : 0 < 2 * (D + 12) := by linarith
  have pos : 0 < η := lt_min (by norm_num) (div_pos eps den)
  have small : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have prod : η * (2 * (D + 12)) ≤ ε := (le_div_iff₀ den).mp (min_le_right _ _)
  obtain ⟨N,hn⟩ := typical η pos small
  obtain ⟨M,hm⟩ := exists_nat_gt (24 / ε)
  refine ⟨max N M,?_⟩
  intro n big G
  obtain ⟨b,hb,exc⟩ := hn n (le_trans (le_max_left _ _) big) G
  have aux : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) big
  have large := (div_lt_iff₀ eps).mp (lt_of_lt_of_le hm aux)
  have nn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have bound : D * η * n + 3 * b ≤ ε * n := by
    linarith [mul_le_mul_of_nonneg_right prod nn]
  have bound' : D * η * n + b ≤ ε * n := by
    linarith [Nat.cast_nonneg (α := ℝ) b]
  have five := G.five_count b
  have join := G.join_count b
  rw [Fintype.card_fin] at five join
  constructor
  · calc
      _ ≤ ((G.exceptional b).card : ℝ) * n + b * (n : ℝ)^4 := by exact_mod_cast five
      _ ≤ (D * η * (n : ℝ)^4) * n + b * (n : ℝ)^4 :=
        add_le_add_left (mul_le_mul_of_nonneg_right exc nn) _
      _ = (D * η * n + b) * (n : ℝ)^4 := by ring
      _ ≤ (ε * n) * (n : ℝ)^4 := mul_le_mul_of_nonneg_right bound' (pow_nonneg nn _)
      _ = _ := by ring
  · calc
      _ ≤ ((G.exceptional b).card : ℝ) * (n : ℝ)^3 + 3 * b * (n : ℝ)^6 := by exact_mod_cast join
      _ ≤ (D * η * (n : ℝ)^4) * (n : ℝ)^3 + 3 * b * (n : ℝ)^6 :=
        add_le_add_left (mul_le_mul_of_nonneg_right exc (pow_nonneg nn _)) _
      _ = (D * η * n + 3 * b) * (n : ℝ)^6 := by ring
      _ ≤ (ε * n) * (n : ℝ)^6 := mul_le_mul_of_nonneg_right bound (pow_nonneg nn _)
      _ = _ := by ring

end Erdos917.Critical

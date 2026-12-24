module

public import SevenInteger
public import Mathlib.Data.Rat.Cast.Order

/-! Exact rational LDLᵀ certificates imply the real quadratic-form hypotheses. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

theorem form_squares {d : ℕ} (Q L : Fin d → Fin d → ℝ) (D v : Fin d → ℝ)
    (formula : ∀ i j, Q i j = ∑ t, L i t * D t * L j t) :
    bilinear Q v v = ∑ t, D t * (∑ i, v i * L i t)^2 := by
  calc
    _ = ∑ i, ∑ j, ∑ t, v i * (L i t * D t * L j t) * v j := by
      simp only [bilinear, formula, mul_sum, sum_mul]
    _ = ∑ t, ∑ i, ∑ j, v i * (L i t * D t * L j t) * v j := by
      rw [sum_comm (s := univ) (t := univ) (f := fun t i =>
        ∑ j, v i * (L i t * D t * L j t) * v j)]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro t _
      rw [sq, sum_mul, mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun _ _ => by ring

namespace RawBlock
variable (B : RawBlock)

@[expose] def matrixZ (i j : Fin B.Q.size) : ℤ := (B.Q[i])[j.val]?.getD 0

/-- Rational witnesses. The diagonal must be positive and every entry of Q
must agree with the reconstructed matrix. No order or triangularity is needed. -/
@[expose] def HasLDL : Prop :=
  ∃ (L : Fin B.Q.size → Fin B.Q.size → ℚ) (D : Fin B.Q.size → ℚ),
    (∀ t, 0 < D t) ∧ ∀ i j, (B.matrixZ i j : ℚ) = ∑ t, L i t * D t * L j t

theorem psd_of_ldl (check : B.HasLDL) : B.read.PSD := by
  obtain ⟨L,D,pos,formula⟩ := check
  have h (i j : Fin B.Q.size) : B.matrix i j =
      ∑ t, (L i t : ℝ) * (D t : ℝ) * (L j t : ℝ) := by
    have q := congrArg (fun x : ℚ => (x : ℝ)) (formula i j)
    change (B.matrixZ i j : ℝ) = _
    simpa using q
  intro v
  change 0 ≤ bilinear B.matrix v v
  rw [form_squares B.matrix (fun i j => L i j) (fun t => D t) v h]
  exact sum_nonneg fun t _ => mul_nonneg
    (show (0 : ℝ) ≤ D t by exact_mod_cast (pos t).le) (sq_nonneg _)

end RawBlock
end Erdos917.Critical

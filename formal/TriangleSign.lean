module

public import Quarter

/-! The integer expression used in the seven-vertex certificate. -/
public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical
variable {V : Type} [Fintype V] (G : Critical V) {a b c : V}

omit [Fintype V] in
theorem signed_arithmetic (r s x y m : ℕ)
    (bound : (2*r-x)*(2*s-y) ≤ 4*m) :
    0 ≤ (1024*(m:ℤ) - 256*(2*(r:ℤ)-x)*(2*(s:ℤ)-y)
      + (8*(2*(r:ℤ)-x+ (2*(s:ℤ)-y))-5*((r:ℤ)+s))^2) := by
  let d := 2*(r:ℤ)-x
  let e := 2*(s:ℤ)-y
  let q := 5*((r:ℤ)+s)
  have nonneg : 0 ≤ (m:ℤ) := by omega
  have pos : 0 ≤ q := by unfold q; omega
  change 0 ≤ (1024*(m:ℤ) - 256*d*e + (8*(d+e)-q)^2)
  have slack : 0 ≤ (8*(d+e)-q)^2 := sq_nonneg _
  by_cases a : 0 ≤ d
  · by_cases b : 0 ≤ e
    · have h : d*e ≤ 4*(m:ℤ) := by
        have h₁ : d = ((2*r-x : ℕ) : ℤ) := by unfold d at *; omega
        have h₂ : e = ((2*s-y : ℕ) : ℤ) := by unfold e at *; omega
        rw [h₁,h₂]
        exact_mod_cast bound
      nlinarith only [h,slack]
    nlinarith only [nonneg,slack,mul_nonpos_of_nonneg_of_nonpos a (le_of_not_ge b)]
  by_cases b : 0 ≤ e
  · nlinarith only [nonneg,slack,mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge a) b]
  have c := mul_nonpos_of_nonpos_of_nonneg (show d+e ≤ 0 by omega) pos
  nlinarith only [nonneg,c,sq_nonneg q,sq_nonneg (d-e)]

theorem signed_triangle (tri : G.Triangle a b c) :
    let r : ℤ := (G.Y a b c).card
    let s : ℤ := (G.Y b a c).card
    let d := 2*r - ((G.X a b c).card : ℤ)
    let e := 2*s - ((G.X b a c).card : ℤ)
    0 ≤ 1024 * (G.miss (G.Y a b c) (G.Y b a c) : ℤ)
      - 256*d*e + (8*(d+e)-5*(r+s))^2 :=
  signed_arithmetic _ _ _ _ _ (G.triangle_bound tri)

end Erdos917.Critical

module

public import Stripes

/-! Three elementary inequalities for the sizes of the colour classes. -/
public section
namespace Erdos917.Totals

theorem light {x y z u v w D E : ℕ} (xy : x ≤ y) (xz : x ≤ z)
    (h₁ : D ≤ 2*(x+y)) (h₂ : D ≤ 2*(x+z)) (h₃ : E ≤ 2*(v+w))
    (h₄ : E ≤ u+v+w) :
    D*E ≤ 4*(x*u + y*v + z*w) := by
  by_cases h : D ≤ 4*x
  · have a := Nat.mul_le_mul_right v xy
    have b := Nat.mul_le_mul_right w xz
    have c := Nat.mul_le_mul h h₄
    nlinarith only [a,b,c]
  have e := Nat.sub_add_cancel (show 4*x ≤ D by omega)
  have a := Nat.mul_le_mul_right v h₁
  have b := Nat.mul_le_mul_right w h₂
  have c := Nat.mul_le_mul_left (D-4*x) h₃
  have f := Nat.mul_le_mul_left x h₄
  have g := congrArg (fun t => t*E) e
  have k := congrArg (fun t => t*(v+w)) e
  nlinarith only [a,b,c,f,g,k]

theorem single {x y z v w D E d Y m t : ℕ}
    (h₁ : D ≤ 2*(x+y)) (h₂ : D ≤ 2*(x+z))
    (h₃ : E = d + 2*(v+w)) (h₄ : 2*(v+w) ≤ Y)
    (h₅ : D*d + 2*x*Y ≤ 4*m) (h₆ : y*v+z*w+m ≤ t) :
    D*E ≤ 4*t := by
  have a := Nat.mul_le_mul_right v h₁
  have b := Nat.mul_le_mul_right w h₂
  have c := Nat.mul_le_mul_left x h₄
  have e := congrArg (fun n => D*n) h₃
  nlinarith only [a,b,c,e,h₅,h₆]

theorem double {x y z w D E d e X Y m n t p : ℕ}
    (h₁ : D = d + 2*(x+z)) (h₂ : E = e + 2*(y+w))
    (h₃ : D ≤ X) (h₄ : E ≤ Y)
    (h₅ : D*e + 2*p + 2*x*Y ≤ 4*m) (h₆ : E*d + 2*p + 2*y*X ≤ 4*n)
    (h₇ : m+n+z*w ≤ t+p) :
    D*E ≤ 4*t := by
  have a := Nat.mul_le_mul_left y h₃
  have b := Nat.mul_le_mul_left x h₄
  have c := congrArg (fun s => E*s) h₁
  have g := congrArg (fun s => D*s) h₂
  have h : 2*z ≤ D := by omega
  have j := Nat.mul_le_mul_left (D-2*z) (show 2*w ≤ E by omega)
  have q := Nat.sub_add_cancel h
  have r := congrArg (fun s => s*w) q
  have u := congrArg (fun s => s*E) q
  nlinarith only [a,b,c,g,j,r,u,h₅,h₆,h₇]

end Erdos917.Totals

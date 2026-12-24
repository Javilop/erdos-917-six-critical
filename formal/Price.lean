module

public import Layers

/-! A weighted inequality for one independent side of a triangle. -/
public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical
variable {V : Type} (G : Critical V)

@[expose] def pay (d : ℕ) (A B : Finset V) (x : V) : ℕ :=
  let t := d - G.defect B x
  if x ∈ A then d * t else t * t

@[expose] def receive (d : ℕ) (U A B : Finset V) (x : V) : ℕ :=
  let z := d - (d - G.defect B x)
  if x ∈ U then (if x ∈ A then z * z else d * z) else d * d

theorem pay_le (d : ℕ) (A B : Finset V) (x : V) :
    G.pay d A B x ≤ d*d := by
  have h := Nat.sub_le d (G.defect B x)
  simp only [pay]
  split
  · exact Nat.mul_le_mul_left d h
  · exact Nat.mul_le_mul h h

theorem receive_le (d : ℕ) (U A B : Finset V) (x : V) :
    G.receive d U A B x ≤ d*d := by
  have h := Nat.sub_le d (d-G.defect B x)
  simp only [receive]
  split
  · split
    · exact Nat.mul_le_mul h h
    · exact Nat.mul_le_mul_left d h
  · exact le_rfl

theorem fit (d : ℕ) (U A B : Finset V) (ind : G.Independent A)
    {r w : V} (e : G.adj r w)
    (pair : w ∈ U → d ≤ G.defect B r + G.defect B w) :
    G.pay d A B r ≤ G.receive d U A B w := by
  by_cases hw : w ∈ U
  · have h := pair hw
    have le : d - G.defect B r ≤ d - (d - G.defect B w) := by omega
    simp only [receive,ite_eq_left hw,pay]
    by_cases hr : r ∈ A
    · have hwa : w ∉ A := fun h' => ind r hr w h' e
      rw [ite_eq_left hr,ite_eq_right hwa]
      exact Nat.mul_le_mul_left d le
    rw [ite_eq_right hr]
    split
    · exact Nat.mul_le_mul le le
    · exact Nat.mul_le_mul (Nat.sub_le _ _) le
  simpa only [receive,ite_eq_right hw] using G.pay_le d A B r

theorem inside (d m : ℕ) :
    d^3 + d * ((d-(d-m)) * (d-(d-m))) ≤ (d-m) * (d*(d-m)) + d^2 * (2*m) := by
  generalize he : d - m = t
  generalize hz : d - t = z
  have h : d = t+z := by omega
  have h' : z ≤ m := by omega
  calc
    _ = t * (d*t) + d^2 * (2*z) := by rw [h]; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h')) _

theorem outside (d m : ℕ) :
    d^3 + d * (d * (d-(d-m))) ≤ (d-m) * ((d-m)*(d-m)) + d^2 * (4*m) := by
  generalize he : d - m = t
  generalize hz : d - t = z
  have h : d = t+z := by omega
  have h' : z ≤ m := by omega
  calc
    _ ≤ d^3 + d * (d*z) + (2*z^3+3*z^2*t) := Nat.le_add_right _ _
    _ = t * (t*t) + d^2 * (4*z) := by rw [h]; ring
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h')) _

theorem cost (d : ℕ) (U A B : Finset V) (r : V) (hr : r ∈ U) :
    d^3 + d*G.receive d U A B r + d^2 * (if r ∈ A then 2*G.defect B r else 0)
     ≤ (d-G.defect B r)*G.pay d A B r + d^2*(4*G.defect B r) := by
  simp only [receive,ite_eq_left hr,pay]
  by_cases h : r ∈ A
  · simp only [ite_eq_left h]
    have hh := Nat.add_le_add_right (inside d (G.defect B r)) (d^2 * (2 * G.defect B r))
    exact hh.trans (le_of_eq (by ring))
  simpa only [ite_eq_right h,mul_zero,add_zero] using outside d (G.defect B r)

end Erdos917.Critical

module

public import FourShape
public import SignKernel

/-! Expand the ordered cost of a group into ordinary scalar costs of its tokens. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Sweep
open Erdos917.Critical

structure Vertex where
  S : Finset Idx
  T : Finset Idx
  parent : Finset Idx
  special : Finset Idx
  F : Finset Idx
  forced : Idx → Finset Idx

inductive Atom
  | blank
  | large (v : Vertex)
  | small (i : Idx)
  | spare (i : Idx)

open Atom

@[expose] def vertex (A : Shape) (x : Option Idx) : Vertex :=
  ⟨A.mask x,A.hit x,univ.filter (fun k => x = some k),
    univ.filter (fun k => A.Special x k),A.F x,
    fun j => univ.filter (A.Forces x j)⟩

@[expose] def clash (a b : Vertex) : Prop :=
  (∃ j, (a.forced j ∩ b.forced j).Nonempty) ∨
    (a.special ∩ b.parent).Nonempty ∨ (a.parent ∩ b.special).Nonempty ∨
    (a.special ∩ b.special).Nonempty

@[expose] def price (r : Row) (a b : Vertex) : ℕ :=
  (r.p a.S.card * (a.F ∩ b.T).card + r.p b.S.card * (b.F ∩ a.T).card) /
    (1 + if a.S.card = b.S.card then 1 else 0)

@[expose] def feeLeft (r : Row) (a b : Vertex) : ℕ :=
  if a.S.card ≤ b.S.card then
    if clash a b then 0 else r.b (Shape.key a.S b.S) - price r a b
  else 0

@[expose] def gain (r : Row) : Atom → Atom → ℤ
  | large a, large b => Shape.base r a.S b.S - (feeLeft r a b : ℤ)
  | small i, large b => Shape.base r {i} b.S
  | large a, small j => Shape.base r a.S {j}
  | small i, small j => Shape.base r {i} {j}
  | large a, spare j => if j ∈ a.F then -(r.p a.S.card : ℤ) else 0
  | small i, spare j => if j = i then -(r.u : ℤ) else 0
  | _, _ => 0

@[expose] def tally (A : Shape) (f : Atom → ℤ) : ℤ :=
  (∑ x ∈ A.nodes, f (large (vertex A x))) +
  (∑ i, (A.singles i : ℤ) * f (small i)) +
  (∑ i, (A.extra i : ℤ) * f (spare i))

variable (A B : Shape) (r : Row)

theorem clash_iff (x y : Option Idx) : clash (vertex A x) (vertex B y) ↔ A.Forbidden B x y := by
  simp [clash,vertex,Shape.Forbidden,Finset.Nonempty]

theorem residual_eq (x y : Option Idx) :
    feeLeft r (vertex A x) (vertex B y) = A.residual B r x y := by
  simp only [feeLeft,clash_iff,Shape.residual]
  rfl

theorem large_tally (x : Option Idx) :
    tally B (gain r (large (vertex A x))) =
      B.actual (Shape.base r (A.mask x)) - ((∑ y ∈ B.nodes, A.residual B r x y : ℕ) : ℤ)
      - ((r.p (A.mask x).card * ∑ i ∈ A.F x, B.extra i : ℕ) : ℤ) := by
  have spareSum :
      ∑ i, (B.extra i : ℤ) * gain r (large (vertex A x)) (spare i) =
      -((r.p (A.mask x).card * ∑ i ∈ A.F x, B.extra i : ℕ) : ℤ) := by
    calc
      _ = ∑ i, (if i ∈ A.F x then -(r.p (A.mask x).card : ℤ) * B.extra i else 0) := by
        apply sum_congr rfl
        intro i _
        by_cases hit : i ∈ A.F x <;> simp [gain,vertex,hit,mul_comm]
      _ = _ := by
        rw [sum_ite_mem,univ_inter,← mul_sum,neg_mul,Nat.cast_mul,Nat.cast_sum]
  unfold tally Shape.actual
  rw [spareSum]
  simp only [gain,residual_eq,sum_sub_distrib,Nat.cast_sum,Nat.cast_mul]
  change ((∑ y ∈ B.nodes, Shape.base r (A.mask x) (B.mask y)) -
      (∑ y ∈ B.nodes, (A.residual B r x y : ℤ))) +
      (∑ i, (B.singles i : ℤ) * Shape.base r (A.mask x) {i}) + _ = _
  rw [sub_add_eq_add_sub,← sub_eq_add_neg]

theorem small_tally (i : Idx) :
    tally B (gain r (small i)) = B.actual (Shape.base r {i}) - (r.u : ℤ) * B.extra i := by
  have h : ∑ j, (B.extra j : ℤ) * gain r (small i) (spare j) = -(r.u : ℤ) * B.extra i := by
    rw [sum_eq_single i]
    · simp [gain,mul_comm]
    · exact fun j _ ne => by simp [gain,ne]
    · simp
  unfold tally Shape.actual
  rw [h,neg_mul,← sub_eq_add_neg]
  simp only [gain,vertex]

theorem spare_tally (i : Idx) : tally B (gain r (spare i)) = 0 := by
  simp [tally,gain]

theorem bill_expansion : tally A (fun x => tally B (gain r x)) = A.bill B r := by
  rw [tally,Shape.bill,Shape.actual]
  simp only [large_tally,small_tally,spare_tally,mul_zero,sum_const_zero,add_zero,
    mul_sub,sum_sub_distrib,Nat.cast_sum,Nat.cast_mul]
  have term (i : Idx) : (A.singles i : ℤ) * ((r.u : ℤ) * B.extra i) =
      (r.u : ℤ) * A.singles i * B.extra i := by ring
  simp_rw [term]
  ring

end Erdos917.Sweep

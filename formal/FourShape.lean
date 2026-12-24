module

public import FourRows

/-! A graph-independent statement of the finite sign check in Lemma 8. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

/-- A centre mask, its touched positions, used labels and parent contacts,
and the number of surplus slots of each index. -/
structure Shape where
  S : Finset Idx
  T : Finset Idx
  L : Finset Idx
  idx : Idx → Idx
  extra : Idx → ℕ

namespace Shape

variable (A B : Shape)

/-- `none` is the centre and `some k` names the parent of label `k`. -/
@[expose] def nodes : Finset (Option Idx) := insert none (A.L.image some)
@[expose] def mask : Option Idx → Finset Idx
  | none => A.S
  | some k => {k,A.idx k}
@[expose] def hit : Option Idx → Finset Idx
  | none => A.T
  | some k => {A.idx k}
@[expose] def contacts (i : Idx) : ℕ := (A.nodes.filter fun x => i ∈ A.hit x).card
@[expose] def singles (i : Idx) : ℕ := A.contacts i - A.extra i
@[expose] def R (j : Idx) : Finset Idx :=
  (A.S \ A.T).filter fun k => k ∈ A.L → A.idx k = j

/-- Precisely the restrictions in the group enumeration. We choose the
default `idx k = k` at unused labels to give each choice one encoding. -/
@[expose] def Valid : Prop :=
  2 ≤ A.S.card ∧ A.T ⊆ A.S ∧ (A.S.card = 2 → A.T = ∅) ∧ A.L ⊆ A.S \ A.T ∧
  (∀ k, k ∈ A.L ↔ A.idx k ≠ k) ∧
  (∀ j, j ∉ A.S → (A.R j).Nonempty) ∧
  ∀ i, A.extra i ≤ A.contacts i

@[expose] def Forces (x : Option Idx) (j k : Idx) : Prop :=
  j ∉ A.mask x ∧ (x = some k ∨ (x = none ∧ A.R j = {k}))

@[expose] def F (x : Option Idx) : Finset Idx := univ.filter fun k => ∃ j, A.Forces x j k
@[expose] def Special (x : Option Idx) (k : Idx) : Prop := x = none ∧ k ∈ A.F x ∧ k ∈ A.L

@[expose] def Forbidden (x y : Option Idx) : Prop :=
  (∃ j k, A.Forces x j k ∧ B.Forces y j k) ∨
  (∃ k, A.Special x k ∧ y = some k) ∨
  (∃ k, x = some k ∧ B.Special y k) ∨
  (∃ k, A.Special x k ∧ B.Special y k)

@[expose] def key (s t : Finset Idx) : ℕ := 100 * s.card + 10 * t.card + (s ∩ t).card
@[expose] def base (r : Row) (s t : Finset Idx) : ℤ :=
  if s.card ≤ t.card then r.c (key s t) else 0

/-- Apply an integer function to the masks of all actual vertices.
Identical singleton masks have their full multiplicity. -/
@[expose] def actual (f : Finset Idx → ℤ) : ℤ :=
  (∑ x ∈ A.nodes, f (A.mask x)) + ∑ i, (A.singles i : ℤ) * f {i}

@[expose] def price (r : Row) (x y : Option Idx) : ℕ :=
  (r.p (A.mask x).card * (A.F x ∩ B.hit y).card +
   r.p (B.mask y).card * (B.F y ∩ A.hit x).card) /
   (1 + if (A.mask x).card = (B.mask y).card then 1 else 0)

@[expose] def residual (r : Row) (x y : Option Idx) : ℕ :=
  if (A.mask x).card ≤ (B.mask y).card then
    if A.Forbidden B x y then 0 else
      r.b (key (A.mask x) (B.mask y)) - A.price B r x y
  else 0

/-- The ordered group cost, with surplus symbols only in the second
slot. Each of the four lines corresponds to one kind of contribution. -/
@[expose] def bill (r : Row) : ℤ :=
  A.actual (fun s => B.actual (base r s))
  - ((∑ x ∈ A.nodes, ∑ y ∈ B.nodes, A.residual B r x y : ℕ) : ℤ)
  - ((∑ i, r.u * A.singles i * B.extra i : ℕ) : ℤ)
  - ((∑ x ∈ A.nodes, r.p (A.mask x).card * ∑ i ∈ A.F x, B.extra i : ℕ) : ℤ)

end Shape

/-- The finite check remains an explicit premise. Its variables are two
four-index shapes. It says nothing about graphs, asymptotics or witnesses. -/
@[expose] def Row.Sound (r : Row) : Prop :=
  ∀ A B : Shape, A.Valid → B.Valid → 0 ≤ A.bill B r + B.bill A r

end Erdos917.Critical

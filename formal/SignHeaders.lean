module

public import SignRadix

/-! Check all thirteen fields of every active header against the original shape definitions. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Sweep
open Erdos917.Critical

open Atom

@[expose] def gate (A : Shape) (j : I) : Bool :=
  decide (j ∈ A.S) || !(Nat.beq (A.R j).card 0)

/-- Only a necessary condition. Unused rows need no witnesses. -/
@[expose] def active (A : Shape) : Bool :=
  decide (2 ≤ A.S.card) && (!(Nat.beq A.S.card 2) || Nat.beq A.T.card 0) &&
    gate A 0 && gate A 1 && gate A 2 && gate A 3

@[expose] def fixed (A : Shape) (x : Option I) (j : I) : Finset I :=
  if j ∈ A.mask x then ∅ else
    match x with
    | none => if (A.R j).card = 1 then A.R j else ∅
    | some k => {k}

@[expose] def computed (A : Shape) (x : Option I) : Vertex :=
  let p := fixed A x
  let f := p 0 ∪ p 1 ∪ p 2 ∪ p 3
  ⟨A.mask x,A.hit x,x.toFinset,if x = none then f ∩ A.L else ∅,f,p⟩

@[expose] def read (t v i : ℕ) := contents t (code v i)

@[expose] def sameCell (a b : Cell) :=
  Nat.beq a.tag b.tag && Nat.beq a.s b.s && Nat.beq a.t b.t &&
  Nat.beq a.parent b.parent && Nat.beq a.special b.special &&
  Nat.beq a.f b.f && Nat.beq a.piv b.piv

theorem sameCell_true (a b : Cell) : sameCell a b = true ↔ a = b := by
  cases a
  cases b
  simp [sameCell,Nat.beq_eq,and_assoc]

@[expose] def checkLabel (d : Sheet) (t i : ℕ) (A : Shape) (k : I) : Bool :=
  sameCell (read t (d.parent k) i) (serial (if k ∈ A.L then large (computed A (some k)) else blank)) &&
  sameCell (read t (d.ordinary k) i) (serial (if k ∈ slots A then small (A.idx k) else blank)) &&
  sameCell (read t (d.surplus k) i) (serial (if k ∈ slots A then spare (A.idx k) else blank))

@[expose] def checkHeader (d : Sheet) (t i : ℕ) : Bool :=
  let A := header i
  !(active A) ||
    (sameCell (read t d.core i) (serial (large (computed A none))) &&
      checkLabel d t i A 0 && checkLabel d t i A 1 &&
      checkLabel d t i A 2 && checkLabel d t i A 3)

end Erdos917.Sweep

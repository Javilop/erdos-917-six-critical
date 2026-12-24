module

public import SignCells
public import SignData

/-! Certify the entries against the actual row functions in FourRows. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Sweep
open Erdos917.Critical

@[expose] def run (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => p n && run p n

theorem run_spec {p : ℕ → Bool} {n i : ℕ} (h : run p n = true) (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [run,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|a
    · exact h.1
    · exact ih h.2 a

@[expose] def entry (r : Row) (m t i j : ℕ) : Bool :=
  let a := contents t i
  let b := contents t j
  decide ((fee m i j : ℤ) = (bias : ℤ) + amount r a b + amount r b a)

@[expose] def Covers (p : ℕ → Bool) (start n : ℕ) : Prop :=
  ∀ i, start ≤ i → i < start+n → p i = true

@[expose] def ranged (p : ℕ → Bool) (start n : ℕ) : Bool :=
  run (fun i => p (i+start)) n

theorem covers {p : ℕ → Bool} {start n : ℕ} (h : ranged p start n = true) :
    Covers p start n := by
  intro i lo hi
  unfold ranged at h
  have e := run_spec h (show i-start < n by omega)
  rwa [Nat.sub_add_cancel lo] at e

theorem Covers.join {p : ℕ → Bool} {start n k : ℕ}
    (a : Covers p start n) (b : Covers p (start+n) k) : Covers p start (n+k) := by
  intro i lo hi
  by_cases h : i < start+n
  · exact a i lo h
  · exact b i (by omega) (by omega)

@[expose] def tableLine (r : Row) (m t i : ℕ) : Bool := run (entry r m t i) 256

@[expose] def MatrixOK (r : Row) (m t : ℕ) : Prop :=
  ∀ i j, i < 256 → j < 256 →
  (fee m i j : ℤ) = (bias : ℤ) + amount r (contents t i) (contents t j) +
      amount r (contents t j) (contents t i)

theorem matrix_ok {r : Row} {m t : ℕ}
    (h : Covers (tableLine r m t) 0 256) : MatrixOK r m t := by
  intro i j hi hj
  have hp := h i (by omega) hi
  unfold tableLine at hp
  exact of_decide_eq_true (run_spec hp hj)

end Erdos917.Sweep

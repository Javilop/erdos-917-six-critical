module

public import SevenFinal

/-! Interpretation of [r,m,L,Q] from the seven-vertex certificate.
The root mask and both extension masks use lexicographic pairs.
The separate graph enumeration word in check.py uses a different order. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

/-- Only pairs i < j with j ≥ start are packed. The first pair gives the low bit.
For the root code use start = 0. For the extension code use start = r. -/
@[expose] def packBits {m : ℕ} (start : ℕ) (p : Fin m → Fin m → Bool) : ℕ :=
  (List.finRange m).foldr (fun i outer =>
    (List.finRange m).foldr (fun j inner =>
      if i < j ∧ start ≤ j.val then (if p i j then 1 else 0) + 2 * inner
      else inner) outer) 0

/-- The extra fields k and fit make the block arities explicit. -/
structure RawBlock where
  r : ℕ
  k : ℕ
  fit : r + (k + k) = 7
  m : ℕ
  L : Array ℤ
  Q : Array (Array ℤ)

namespace RawBlock
variable (B : RawBlock)

@[expose] def flag (p : (Fin B.r ⊕ Fin B.k) → (Fin B.r ⊕ Fin B.k) → Prop) : ℤ :=
  let root := packBits (m := B.r) 0 (fun i j => decide (p (.inl i) (.inl j)))
  let ext := packBits (m := B.r + B.k) B.r
    (fun i j => decide (p (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)))
  if root = B.m then B.L[ext]?.getD 0 else 0

@[expose] def sign (a : ℤ) : ℝ := if a < 0 then -1 else 1

@[expose] def signedUnit {d : ℕ} (a : ℤ) (i : Fin d) : ℝ :=
  if i.val + 1 = a.natAbs then sign a else 0

@[expose] def matrix (i j : Fin B.Q.size) : ℝ :=
  ((B.Q[i])[j.val]?.getD 0 : ℤ)

@[expose] def read : SevenBlock where
  r := B.r
  k := B.k
  fit := B.fit
  d := B.Q.size
  Q := B.matrix
  lookup p := signedUnit (B.flag p)

/-- A zero flag returns the zero vector, as does a flag beyond the dimension. -/
theorem signedUnit_absent {d : ℕ} {a : ℤ} (h : ¬ (0 < a.natAbs ∧ a.natAbs ≤ d)) :
    signedUnit (d := d) a = fun _ => 0 := by
  funext i
  exact ite_eq_right (by omega)

theorem signedUnit_present {d : ℕ} {a : ℤ} (h : 0 < a.natAbs ∧ a.natAbs ≤ d) :
    signedUnit (d := d) a =
      fun i => if i = (⟨a.natAbs - 1,by omega⟩ : Fin d) then sign a else 0 := by
  funext i
  unfold signedUnit
  congr 1
  apply propext
  rw [Fin.ext_iff]
  simp only
  omega

/-- The scalar formula used in the independent table checks. -/
@[expose] def entry (a b : ℤ) : ℝ :=
  if ha : 0 < a.natAbs ∧ a.natAbs ≤ B.Q.size then
    if hb : 0 < b.natAbs ∧ b.natAbs ≤ B.Q.size then
      sign a * B.matrix ⟨a.natAbs-1,by omega⟩ ⟨b.natAbs-1,by omega⟩ * sign b
    else 0
  else 0

theorem entry_eq (a b : ℤ) :
    bilinear B.matrix (signedUnit a) (signedUnit b) = B.entry a b := by
  unfold entry bilinear
  by_cases ha : 0 < a.natAbs ∧ a.natAbs ≤ B.Q.size
  · rw [dite_eq_left ha, signedUnit_present ha]
    by_cases hb : 0 < b.natAbs ∧ b.natAbs ≤ B.Q.size
    · rw [dite_eq_left hb,signedUnit_present hb]
      simp [ite_mul,mul_ite]
    · rw [dite_eq_right hb,signedUnit_absent hb]
      simp
  · rw [dite_eq_right ha,signedUnit_absent ha]
    simp

theorem read_value (p : Pattern 7) :
    B.read.value p = B.entry
      (B.flag (fun i j => p (B.read.select Sum.inl i) (B.read.select Sum.inl j)))
      (B.flag (fun i j => p (B.read.select Sum.inr i) (B.read.select Sum.inr j))) :=
  B.entry_eq _ _

end RawBlock
end Erdos917.Critical

module

public import SevenData

/-! Integer normalization of the finite checker. No real rounding occurs.
There are exactly 2^21 Boolean words before exclusions. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

abbrev Bits7 := Pair7 → Bool

theorem bit_count : Fintype.card Bits7 = 2097152 := by
  rw [Fintype.card_fun,pair_card,Fintype.card_bool]
  rfl

@[expose] def decode7 (w : Bits7) (i j : Fin 7) : Prop :=
  if h : i < j then w ⟨(i,j),h⟩ = true
  else if g : j < i then w ⟨(j,i),g⟩ = true
  else False

theorem decode_all (p : Pattern 7) (sym : ∀ i j, p i j → p j i) (irr : ∀ i, ¬p i i) :
    ∃ w : Bits7, decode7 w = p := by
  refine ⟨fun e => decide (p e.val.1 e.val.2), ?_⟩
  funext i j
  rcases lt_trichotomy i j with hij|hij|hij
  · simp [decode7,hij]
  · subst j
    simp [decode7,irr]
  · have eq : p j i ↔ p i j := ⟨sym _ _,sym _ _⟩
    simp [decode7,hij,hij.not_gt,eq]

@[expose] def hitZ (p : Prop) : ℤ := if p then 1 else 0

theorem cast_hitZ (p : Prop) : (hitZ p : ℝ) = hit p := by
  by_cases hp : p <;> simp [hitZ,hit,hp]

@[expose] def fourZ (r : Row) (j : ℕ) (p : Pattern 7) : ℤ :=
  hitZ (rootClique p) * maskPair r (fourMask p 4) (fourMask p 5) (p 4 5) *
    hitZ ((fourMask p 6).card = j)

theorem cast_fourZ (r : Row) (j : ℕ) (p : Pattern 7) :
    (fourZ r j p : ℝ) = fourScore r j p := by
  simp only [fourZ,Int.cast_mul,cast_hitZ,fourScore]

@[expose] def triDZ (p : Pattern 7) (a b c v : Fin 7) : ℤ :=
  2 * hitZ (triY p Eq a b c v) - hitZ (triX p Eq a b c v)

@[expose] def triLZ (p : Pattern 7) (v : Fin 7) : ℤ :=
  8 * (triDZ p 0 1 2 v + triDZ p 1 0 2 v) -
    5 * (hitZ (triY p Eq 0 1 2 v) + hitZ (triY p Eq 1 0 2 v))

@[expose] def triangleZ (p : Pattern 7) : ℤ :=
  hitZ (p 0 1 ∧ p 0 2 ∧ p 1 2) *
    (1024 * hitZ (triY p Eq 0 1 2 3 ∧ triY p Eq 1 0 2 4 ∧ ¬p 3 4)
      - 256 * (triDZ p 0 1 2 3 * triDZ p 1 0 2 4) + triLZ p 3 * triLZ p 4) *
    hitZ (triY p Eq 1 0 2 5 ∧ triY p Eq 0 1 2 6 ∧ p 5 6)

theorem cast_triangleZ (p : Pattern 7) : (triangleZ p : ℝ) = triangleScore p Eq := by
  unfold triangleZ triangleScore triLZ triL triDZ triD
  push_cast
  simp only [cast_hitZ]

namespace RawBlock
variable (B : RawBlock)

@[expose] def signZ (a : ℤ) : ℤ := if a < 0 then -1 else 1

theorem cast_signZ (a : ℤ) : (signZ a : ℝ) = sign a := by
  by_cases h : a < 0 <;> simp [signZ,sign,h]

/-- Row and column indices in the certificate start at one. -/
@[expose] def entryZ (a b : ℤ) : ℤ :=
  if ha : 0 < a.natAbs ∧ a.natAbs ≤ B.Q.size then
    if 0 < b.natAbs ∧ b.natAbs ≤ B.Q.size then
      signZ a * ((B.Q[a.natAbs-1]'(by omega))[b.natAbs-1]?.getD 0) * signZ b
    else 0
  else 0

theorem cast_entryZ (a b : ℤ) : (B.entryZ a b : ℝ) = B.entry a b := by
  unfold entryZ entry
  by_cases ha : 0 < a.natAbs ∧ a.natAbs ≤ B.Q.size
  · rw [dite_eq_left ha, dite_eq_left ha]
    by_cases hb : 0 < b.natAbs ∧ b.natAbs ≤ B.Q.size
    · rw [ite_eq_left hb,dite_eq_left hb]
      simp only [Int.cast_mul,cast_signZ]
      rfl
    · rw [ite_eq_right hb,dite_eq_right hb,Int.cast_zero]
  · rw [dite_eq_right ha,dite_eq_right ha,Int.cast_zero]

@[expose] def valueZ (p : Pattern 7) : ℤ :=
  B.entryZ
    (B.flag (fun i j => p (B.read.select Sum.inl i) (B.read.select Sum.inl j)))
    (B.flag (fun i j => p (B.read.select Sum.inr i) (B.read.select Sum.inr j)))

theorem cast_valueZ (p : Pattern 7) : (B.valueZ p : ℝ) = B.read.value p := by
  rw [valueZ,cast_entryZ,read_value]

end RawBlock

abbrev Tables := Fin 57 → RawBlock

@[expose] def scoreZ (blocks : Tables) (p : Pattern 7) : ℤ :=
  5565227298197 * fourZ .B 1 p + 2696474176165 * fourZ .B 3 p +
  98632158560 * fourZ .C 1 p + 723288646160 * fourZ .C 2 p +
  19684234910358 * triangleZ p + ∑ i, (blocks i).valueZ p

theorem cast_scoreZ (blocks : Tables) (p : Pattern 7) :
    (scoreZ blocks p : ℝ) = fullScore (fun i => (blocks i).read) p Eq := by
  unfold scoreZ fullScore
  push_cast
  simp only [cast_fourZ,cast_triangleZ,RawBlock.cast_valueZ]

/-- Numerator used by checks/sums.cpp, on denominator 42 · 5040 · 10^14. -/
@[expose] def numerator (blocks : Tables) (p : Pattern 7) : ℤ :=
  (∑ e : Pair7, hitZ (p e.val.1 e.val.2)) * 5040 * 100000000000000 +
  21 * ∑ σ : Order7, scoreZ blocks (relabel p σ)

theorem normalized (blocks : Tables) (p : Pattern 7) :
    (numerator blocks p : ℝ) / (42 * 5040 * 100000000000000) =
      patternEdges p / 42 +
      (∑ σ : Order7, fullScore (fun i => (blocks i).read) (relabel p σ) Eq) /
        (2 * 100000000000000 * 5040) := by
  unfold numerator patternEdges
  push_cast
  simp only [cast_hitZ,cast_scoreZ]
  ring

/-- An integer-only finite premise, with any chosen rational target a / b. -/
@[expose] def IntegerCheck (blocks : Tables) (a b : ℤ) : Prop :=
  ∀ w : Bits7, (∀ σ : Order7, ¬ patternBan (relabel (decode7 w) σ)) →
    b * numerator blocks (decode7 w) ≤ a * (42 * 5040 * 100000000000000)

theorem integer_to_seven {blocks : Tables} {a b : ℤ} (hb : 0 < b)
    (test : IntegerCheck blocks a b) :
    VerifiedOnSeven (fullScore (fun i => (blocks i).read)) ((a : ℝ) / (b : ℝ)) := by
  intro p sym irr ok
  obtain ⟨w,rfl⟩ := decode_all p sym irr
  rw [← normalized]
  apply (div_le_div_iff₀ (by norm_num) (show (0 : ℝ) < b by exact_mod_cast hb)).mpr
  rw [mul_comm _ (b : ℝ)]
  exact_mod_cast test w ok

end Erdos917.Critical

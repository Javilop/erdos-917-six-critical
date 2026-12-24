module

public import SignLanes
public import SignPadding

/-! No carries in any of the nine-term sums, in the per-token rows or in their total. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Sweep
open Erdos917.Critical


@[expose] def Nine.nsum {α : Type} (P : Nine α) (f : α → ℕ) : ℕ :=
  f P.core + four (fun k => f (P.parent k)) + four (fun k => f (P.contact k))

@[expose] def columns (d : Sheet) (q : ℕ) : Nine ℕ := ⟨d.core,d.parent,contact d q⟩

namespace Nine

variable {α : Type} (P : Nine α)

theorem bound {f : α → ℕ} {u : ℕ} (h : ∀ a, f a ≤ u) : P.nsum f ≤ 9 * u := by
  have four_le (g : I → α) : four (fun k => f (g k)) ≤ 4 * u := by
    have a := h (g 0)
    have b := h (g 1)
    have c := h (g 2)
    have d := h (g 3)
    simp only [four]
    omega
  have a := h P.core
  have b := four_le P.parent
  have c := four_le P.contact
  unfold nsum
  omega

theorem four_lane (f : I → ℕ) {i : ℕ} (hi : i < dim)
    (bound : ∀ j < dim, four (fun k => lane (f k) j) < base) :
    lane (four f) i = four (fun k => lane (f k) i) := by
  simp only [four] at bound ⊢
  have ab (j : ℕ) (hj : j < dim) :
      lane (f 0 + f 1) j = lane (f 0) j + lane (f 1) j := by
    apply lane_add hj
    intro w hw
    have := bound w hw
    omega
  have abc (j : ℕ) (hj : j < dim) :
      lane (f 0 + f 1 + f 2) j = lane (f 0) j + lane (f 1) j + lane (f 2) j := by
    rw [lane_add hj,ab j hj]
    intro w hw
    rw [ab w hw]
    have := bound w hw
    omega
  rw [lane_add hi,abc i hi]
  intro j hj
  rw [abc j hj]
  exact bound j hj

theorem lane_nsum (f : α → ℕ) {i : ℕ} (hi : i < dim)
    (bound : ∀ j < dim, P.nsum (fun x => lane (f x) j) < base) :
    lane (P.nsum f) i = P.nsum (fun x => lane (f x) i) := by
  simp only [nsum] at bound ⊢
  have parents (j : ℕ) (hj : j < dim) :
      lane (four (fun k => f (P.parent k))) j = four (fun k => lane (f (P.parent k)) j) := by
    apply four_lane _ hj
    intro w hw
    have := bound w hw
    omega
  have contacts (j : ℕ) (hj : j < dim) :
      lane (four (fun k => f (P.contact k))) j = four (fun k => lane (f (P.contact k)) j) := by
    apply four_lane _ hj
    intro w hw
    have := bound w hw
    omega
  have first (j : ℕ) (hj : j < dim) :
      lane (f P.core + four (fun k => f (P.parent k))) j =
        lane (f P.core) j + four (fun k => lane (f (P.parent k)) j) := by
    rw [lane_add hj,parents j hj]
    intro w hw
    rw [parents w hw]
    have := bound w hw
    omega
  rw [lane_add hi,first i hi,contacts i hi]
  intro j hj
  rw [first j hj,contacts j hj]
  exact bound j hj

theorem cast_nsum (f : α → ℕ) :
    (P.nsum f : ℤ) = P.total (fun a => (f a : ℤ)) := by
  simp only [nsum,four,total,Fin.sum_univ_four,Nat.cast_add]

end Nine

variable (d : Sheet) (m q a : ℕ)

@[expose] def count (d : Sheet) (q i t : ℕ) :=
  (columns d q).nsum (fun x => if code x i = t then 1 else 0)

theorem count_le (i t : ℕ) : count d q i t ≤ 9 := by
  exact Nine.bound _ (u := 1) (f := fun x => if code x i = t then 1 else 0)
    (by intro x; split <;> decide)

theorem multiplicity_lane {i t : ℕ} (hi : i < dim) (ht : t < 256) :
    lane (multiplicity d q t) i = count d q i t := by
  change lane ((columns d q).nsum fun x => same x t) i = _
  rw [Nine.lane_nsum _ _ hi]
  · simp_rw [same_lane hi ht]
    rfl
  · intro j hj
    simp_rw [same_lane hj ht]
    exact (count_le d q j t).trans_lt (by decide)

theorem fee_le (t : ℕ) : fee m a t ≤ 32767 := Nat.lt_succ_iff.mp
  (Nat.mod_lt _ (by decide : 0 < 32768))

@[expose] def subtotal (d : Sheet) (m q a i n : ℕ) : ℕ :=
  ∑ t ∈ range n, fee m a t * count d q i t

theorem subtotal_full (i : ℕ) : subtotal d m q a i 256 =
    (columns d q).nsum (fun x => fee m a (code x i)) := by
  have one (x : ℕ) : (∑ t ∈ range 256, fee m a t * (if code x i = t then 1 else 0)) =
      fee m a (code x i) := by
    rw [sum_eq_single (code x i)]
    · simp
    · intro t _ h
      simp [Ne.symm h]
    · simp [code_lt]
  simp only [subtotal,count,Nine.nsum,four,mul_add,sum_add_distrib,one]

theorem subtotal_le (i : ℕ) {n : ℕ} (hn : n ≤ 256) : subtotal d m q a i n ≤ 9*32767 := by
  apply le_trans (b := subtotal d m q a i 256)
  · exact sum_le_sum_of_subset_of_nonneg (range_mono hn) (by intros; omega)
  rw [subtotal_full]
  exact Nine.bound _ (fun x => fee_le m a (code x i))

theorem subtotal_next (i n : ℕ) : subtotal d m q a i (n+1) =
    fee m a n * count d q i n + subtotal d m q a i n := by
  rw [subtotal,sum_range_succ,add_comm]
  rfl

theorem row_lane {n i : ℕ} (hn : n ≤ 256) (hi : i < dim) :
    lane (row d m q a n) i = subtotal d m q a i n := by
  induction n generalizing i with
  | zero => simp [row,lane,subtotal]
  | succ n ih =>
    have bound (j : ℕ) (hj : j < dim) :
        fee m a n * lane (multiplicity d q n) j < base := by
      rw [multiplicity_lane d q hj hn]
      have h := subtotal_le d m q a j hn
      rw [subtotal_next] at h
      rw [base_value]
      omega
    rw [row,lane_add hi,lane_mul hi bound,multiplicity_lane d q hi hn,
      ih (by omega) hi,subtotal_next]
    intro j hj
    rw [lane_mul hj bound,multiplicity_lane d q hj hn,ih (by omega) hj,← subtotal_next]
    exact (subtotal_le d m q a j hn).trans_lt (by decide)

theorem bank_row (start t k : ℕ) (ht : t < 2^k) :
    bank d m q start t k = row d m q (start+t) 256 := by
  induction k generalizing start t with
  | zero =>
    rw [pow_zero] at ht
    rw [bank,show t = 0 by omega,add_zero]
  | succ k ih =>
    rw [pow_succ] at ht
    rw [bank]
    split
    · exact ih _ _ (by omega)
    · rw [ih _ _ (by omega),show start+2^k+(t-2^k) = start+t by omega]

theorem lookup_lane (i x : ℕ) {j : ℕ} (hj : j < dim) :
    lane (lookup d m q i x) j =
      (columns d q).nsum (fun y => fee m (code x i) (code y j)) := by
  rw [lookup,bank_row _ _ _ _ _ _ (code_lt x i),zero_add,row_lane _ _ _ _ le_rfl hj,subtotal_full]

end Erdos917.Sweep

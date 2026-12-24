module

public import SignSums

/-! Extract the scalar lower bound for any two groups from the packed sign test. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Sweep
open Erdos917.Critical


theorem both_spec {a b x : ℕ} (h : both a b x = true) (p : Bool) :
    nonnegative (x + (if p then b else a)) = true := by
  have ab := Bool.and_eq_true_iff.mp h
  cases p
  · exact ab.1
  · exact ab.2

theorem two_spec {a b c d x : ℕ} (h : two a b c d x = true) (p r : Bool) :
    nonnegative (x + (if p then b else a) + (if r then d else c)) = true := by
  have ab := Bool.and_eq_true_iff.mp h
  cases p
  · exact both_spec ab.1 r
  · exact both_spec ab.2 r

theorem three_spec {a b c d e f x : ℕ} (h : three a b c d e f x = true) (p r s : Bool) :
    nonnegative (x + (if p then b else a) + (if r then d else c) +
      (if s then f else e)) = true := by
  have ab := Bool.and_eq_true_iff.mp h
  cases p
  · exact two_spec ab.1 r s
  · exact two_spec ab.2 r s

theorem complete_spec {a b c d e f g k x : ℕ} (h : complete a b c d e f g k x = true)
    (p r s t : Bool) : nonnegative (x + (if p then b else a) + (if r then d else c) +
      (if s then f else e) + (if t then k else g)) = true := by
  have ab := Bool.and_eq_true_iff.mp h
  cases p
  · exact three_spec ab.1 r s t
  · exact three_spec ab.2 r s t

theorem batch_spec {d : Sheet} {m q offset n i : ℕ}
    (h : batch d m q offset n = true) (hi : i < n) :
    pass d m q (offset+i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [batch,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|a
    · exact h.1
    · exact ih h.2 a

theorem pass_spec {d : Sheet} {m q i : ℕ} (h : pass d m q i = true) (p : ℕ) :
    nonnegative ((columns d p).nsum (lookup d m q i)) = true := by
  unfold pass at h
  have good := complete_spec h (flag p 0) (flag p 1) (flag p 2) (flag p 3)
  have read (k : I) : lookup d m q i (contact d p k) =
      if flag p k then lookup d m q i (d.surplus k) else lookup d m q i (d.ordinary k) := by
    unfold contact
    split <;> rfl
  simpa only [columns,Nine.nsum,four,read,Nat.add_assoc] using good

@[expose] def scalar (d : Sheet) (m p q i j : ℕ) : ℕ :=
  (columns d p).nsum fun x => (columns d q).nsum fun y => fee m (code x i) (code y j)

theorem scalar_le (d : Sheet) (m p q i j : ℕ) : scalar d m p q i j ≤ 81*32767 := by
  exact Nine.bound _ (u := 9*32767) (f := fun x =>
    (columns d q).nsum fun y => fee m (code x i) (code y j))
      (fun x => Nine.bound _ (fun y => fee_le m (code x i) (code y j)))

theorem scalar_lane (d : Sheet) (m p q i : ℕ) {j : ℕ} (hj : j < dim) :
    lane ((columns d p).nsum (lookup d m q i)) j = scalar d m p q i j := by
  rw [Nine.lane_nsum _ _ hj]
  · simp_rw [lookup_lane d m q i _ hj]
    rfl
  intro k hk
  simp_rw [lookup_lane d m q i _ hk]
  exact (scalar_le d m p q i k).trans_lt (by decide)

theorem lower_bound {d : Sheet} {m q i j : ℕ} (p : ℕ)
    (h : batch d m q 0 dim = true) (hi : i < dim) (hj : j < dim) :
    81*bias ≤ scalar d m p q i j := by
  have ok := batch_spec h hi
  rw [zero_add] at ok
  have good := pass_spec ok p
  rw [← scalar_lane _ _ _ _ _ hj]
  apply guard_sound hj good
  intro k hk
  rw [scalar_lane d m p q i hk]
  exact scalar_le d m p q i k

end Erdos917.Sweep

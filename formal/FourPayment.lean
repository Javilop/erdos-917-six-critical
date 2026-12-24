module

public import FourSeats

/-! Charge the two orientations once. The natural quotient matches the exact integer checker. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical.Frame

variable {V : Type} [Fintype V] {G : Critical V} (K : Frame G)
variable {x y z w : V} {i j k l : Idx}

/-- Only adjacent vertices in distinct groups incur a charge. -/
@[expose] def Cross (z w : V) : Prop := G.adj z w ∧ K.owner z ≠ K.owner w
@[expose] def units (z w : V) : ℕ :=
  if K.Cross z w then (K.F z ∩ K.T w).card else 0

theorem flip_cross : K.Cross w z ↔ K.Cross z w :=
  ⟨fun h => ⟨G.symm h.1,h.2.symm⟩,fun h => ⟨G.symm h.1,h.2.symm⟩⟩

theorem unit_bound (hw : w ∈ K.kept) (z : V) :
    K.units z w ≤ ∑ i ∈ K.F z, (if w ∈ K.NB z i then 1 else 0) := by
  unfold units
  split
  next h =>
    rw [sum_boole,Nat.cast_id]
    apply card_le_card
    intro i hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨a,K.memNB.mpr ⟨K.memB.mpr ⟨hw,b⟩,h.1⟩⟩
  next => exact Nat.zero_le _

theorem sum_units (hz : z ∈ K.kept) :
    ∑ w ∈ K.kept, K.units z w ≤ (∑ i ∈ K.F z, K.tau i) + 4 * (5 * K.C.card + 9) := by
  have bound (i : Idx) (hi : i ∈ K.F z) :
      ∑ w ∈ K.kept, (if w ∈ K.NB z i then 1 else 0) ≤ K.tau i + (5 * K.C.card + 9) := by
    have sub : K.NB z i ⊆ K.kept :=
      fun w hw => (K.memB.mp (K.memNB.mp hw).1).1
    rw [sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_eq_right.mpr sub,← add_assoc]
    exact K.surplus hz hi
  calc
    _ ≤ ∑ w ∈ K.kept, ∑ i ∈ K.F z, (if w ∈ K.NB z i then 1 else 0) :=
      sum_le_sum fun _ hw => K.unit_bound hw z
    _ ≤ ∑ i ∈ K.F z, (K.tau i + (5 * K.C.card + 9)) := by
      rw [sum_comm]
      exact sum_le_sum bound
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (four (K.F z))) _

variable (p : ℕ → ℕ)

/-- `p s` denotes `λ_s`. For equal mask sizes, flooring half the price
can only increase the residual cost relative to the rational formula. -/
@[expose] def price (z w : V) : ℕ :=
  (p (K.S z).card * (K.F z ∩ K.T w).card +
   p (K.S w).card * (K.F w ∩ K.T z).card) /
   (1 + if (K.S z).card = (K.S w).card then 1 else 0)

@[expose] def charge (z w : V) : ℕ :=
  if K.Cross z w ∧ (K.S z).card ≤ (K.S w).card then K.price p z w else 0

@[expose] def direct (z w : V) : ℕ := p (K.S z).card * K.units z w
@[expose] def allowance (z : V) : ℕ := p (K.S z).card * ∑ i ∈ K.F z, K.tau i

theorem price_symm (z w : V) : K.price p w z = K.price p z w := by
  unfold price
  rw [add_comm (p (K.S w).card * _)]
  split_ifs <;> first | rfl | omega

/-- Both orders are present for `s=t`. The denominator of two is used
here, before summation over the graph. -/
theorem orientations (z w : V) :
    K.charge p z w + K.charge p w z ≤ K.direct p z w + K.direct p w z := by
  unfold charge direct units
  rw [K.flip_cross (z := z) (w := w),K.price_symm p z w]
  by_cases cross : K.Cross z w
  · simp only [cross,true_and,ite_true]
    unfold price
    split_ifs <;> omega
  · simp [cross]

omit [Fintype V] in
theorem symmetrize (s : Finset V) (f g : V → V → ℕ)
    (h : ∀ z w, f z w + f w z ≤ g z w + g w z) :
    ∑ z ∈ s, ∑ w ∈ s, f z w ≤ ∑ z ∈ s, ∑ w ∈ s, g z w := by
  have a := sum_le_sum (s := s) fun z _ => sum_le_sum (s := s) fun w _ => h z w
  simp only [sum_add_distrib] at a
  have flip (u : V → V → ℕ) :
      ∑ z ∈ s, ∑ w ∈ s, u w z = ∑ z ∈ s, ∑ w ∈ s, u z w := sum_comm
  rw [flip f,flip g] at a
  omega

variable {Lmax : ℕ}

theorem direct_bound (cap : ∀ s, 2 ≤ s → s ≤ 4 → p s ≤ Lmax) (hz : z ∈ K.kept) :
    ∑ w ∈ K.kept, K.direct p z w ≤ K.allowance p z + Lmax * (4 * (5 * K.C.card + 9)) := by
  have a := Nat.mul_le_mul_left (p (K.S z).card) (K.sum_units hz)
  have b := cap _ (K.mem_kept.mp hz).1.2 (four _)
  rw [mul_add] at a
  unfold direct allowance
  rw [← mul_sum]
  exact a.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ b) _)

/-- Finite form of the sum of prices on lines 572–580 of `paper.tex`. -/
theorem payments (cap : ∀ s, 2 ≤ s → s ≤ 4 → p s ≤ Lmax) :
    ∑ z ∈ K.kept, ∑ w ∈ K.kept, K.charge p z w ≤
      (∑ z ∈ K.kept, K.allowance p z) +
      Fintype.card V * (Lmax * (4 * (5 * K.C.card + 9))) := by
  refine (symmetrize _ _ _ (K.orientations p)).trans ?_
  have h := sum_le_sum (s := K.kept) fun _ hz => K.direct_bound p cap hz
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_univ K.kept)) _)

variable (b : V → V → ℕ)

/-- Natural subtraction gives the positive part. -/
@[expose] def residual (z w : V) : ℕ :=
  if K.Forbidden z w then 0 else b z w - K.price p z w

@[expose] def demand (z w : V) : ℕ :=
  if K.Cross z w ∧ (K.S z).card ≤ (K.S w).card then b z w else 0

@[expose] def unpaid (z w : V) : ℕ :=
  if K.owner z ≠ K.owner w ∧ (K.S z).card ≤ (K.S w).card then K.residual p b z w else 0

theorem adjacent_price (hz : z ∈ K.kept) (hw : w ∈ K.kept) :
    K.demand b z w ≤ K.charge p z w + K.unpaid p b z w := by
  unfold demand charge unpaid
  by_cases h : K.Cross z w ∧ (K.S z).card ≤ (K.S w).card
  · have good : ¬K.Forbidden z w := fun bad => K.forbidden_nonedge hz hw h.1.2 bad h.1.1
    rw [ite_eq_left h,ite_eq_left h,ite_eq_left (And.intro h.1.2 h.2),residual,ite_eq_right good]
    omega
  · simp [h]

theorem edge_budget (cap : ∀ s, 2 ≤ s → s ≤ 4 → p s ≤ Lmax) :
    ∑ z ∈ K.kept, ∑ w ∈ K.kept, K.demand b z w ≤
      (∑ z ∈ K.kept, ∑ w ∈ K.kept, K.unpaid p b z w) +
      (∑ z ∈ K.kept, K.allowance p z) +
      Fintype.card V * (Lmax * (4 * (5 * K.C.card + 9))) := by
  have h := sum_le_sum (s := K.kept) fun _ hz =>
    sum_le_sum (s := K.kept) fun _ hw => K.adjacent_price p b hz hw
  simp only [sum_add_distrib] at h
  have a := K.payments p cap
  omega

end Erdos917.Critical.Frame

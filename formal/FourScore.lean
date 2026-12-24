module

public import FourAggregate

/-! Lemma 8 with explicit error, conditional solely on the graph-independent finite row sign. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical.Frame

variable {V : Type} [Fintype V] {G : Critical V} (K : Frame G)
variable {x y z w : V} {i j k l : Idx}
variable (r : Row)

/-- All ordered edge deductions with the eight-entry `b` table, before
the separate `u U` charge and before removing within-group edges. -/
@[expose] def wholeEdge (z w : V) : ℕ :=
  if G.adj z w ∧ (K.S z).card ≤ (K.S w).card then K.edgeRate r z w else 0

theorem whole_pair (z w : V) :
    K.pair r.c r.b z w = Shape.base r (K.S z) (K.S w) - (K.wholeEdge r z w : ℤ) := by
  unfold pair Shape.base wholeEdge edgeRate key Shape.key
  split_ifs <;> simp_all

theorem no_single_fee (h : (K.S z).card = 1 ∨ (K.S w).card = 1) :
    K.wholeEdge r z w = 0 := by
  unfold wholeEdge
  split
  next h' =>
    have := four (K.S w)
    have b := four (K.S z ∩ K.S w)
    exact r.b_low _ (show K.key z w < 200 by unfold key; omega)
  next => rfl

theorem internal (hz : z ∈ K.kept) :
    ∑ w ∈ K.kept, K.wholeEdge r z w ≤
      (∑ w ∈ K.kept, K.demand (K.edgeRate r) z w) + 5 * 2022 := by
  have one (w : V) : K.wholeEdge r z w ≤ K.demand (K.edgeRate r) z w +
      if K.owner w = K.owner z then 2022 else 0 := by
    have cap : K.edgeRate r z w ≤ 2022 := r.b_max _
    unfold wholeEdge demand Cross
    by_cases same : K.owner w = K.owner z
    · rw [ite_eq_left same]
      split_ifs <;> omega
    · simp [Ne.symm same]
  have sum := sum_le_sum (s := K.kept) (fun w _ => one w)
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at sum
  exact sum.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (K.group_five (K.owner_centre hz))) _)

theorem graph_fees :
    ∑ z ∈ K.kept, ∑ w ∈ K.kept, K.wholeEdge r z w ≤
    (∑ z ∈ K.kept, ∑ w ∈ K.kept, K.rawResidual r z w) +
    (∑ z ∈ K.kept, K.allowance r.p z) +
    Fintype.card V * (2022 * (4 * (5 * K.C.card + 9))) + Fintype.card V * (5 * 2022) := by
  have h := sum_le_sum (s := K.kept) fun _ hz => K.internal r hz
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have g := K.edge_budget r.p (K.edgeRate r) (Lmax := 2022) (fun s _ _ => r.p_max s)
  have bound : ∑ z ∈ K.kept, ∑ w ∈ K.kept, K.unpaid r.p (K.edgeRate r) z w ≤
      ∑ z ∈ K.kept, ∑ w ∈ K.kept, K.rawResidual r z w := by
    refine sum_le_sum fun z _ => sum_le_sum fun w _ => ?_
    unfold unpaid rawResidual
    split
    next ht => rw [ite_eq_left ht.2]
    next => exact Nat.zero_le _
  have small := Nat.mul_le_mul_right (5 * 2022) (card_le_univ K.kept)
  omega

variable (A : K.Allocation)

theorem fees_kept :
    ∑ z ∈ K.people A, ∑ w ∈ K.people A, K.wholeEdge r z w =
    ∑ z ∈ K.kept, ∑ w ∈ K.kept, K.wholeEdge r z w := by
  symm
  refine Eq.trans ?_ (sum_subset (K.kept_people A) ?_)
  · apply sum_congr rfl
    intro z _
    exact sum_subset (K.kept_people A) fun _ hw h => K.no_single_fee r (.inr (K.as_single A hw h))
  · intro z hz h
    exact sum_eq_zero fun _ _ => K.no_single_fee r (.inl (K.as_single A hz h))

theorem pair_kept :
    ∑ z ∈ K.people A, ∑ w ∈ K.people A, K.pair r.c r.b z w =
    (∑ z ∈ K.people A, ∑ w ∈ K.people A, Shape.base r (K.S z) (K.S w)) -
      ((∑ z ∈ K.kept, ∑ w ∈ K.kept, K.wholeEdge r z w : ℕ) : ℤ) := by
  simp only [K.whole_pair r,sum_sub_distrib,← Nat.cast_sum,K.fees_kept r A]

theorem u_cost :
    r.u * K.U ≤ r.u * (∑ i, K.used i * K.tau i) + 2022 * ((36 * K.C.card + 4) * Fintype.card V) := by
  have h := Nat.mul_le_mul_left r.u K.total_edges
  rw [mul_add] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ r.u_max) _)

theorem net (sound : r.Sound) :
    (r.u : ℤ) * K.U ≤
      (∑ z ∈ K.people A, ∑ w ∈ K.people A, K.pair r.c r.b z w) +
      (113232 * (K.C.card : ℤ) + 90990) * Fintype.card V := by
  have b := K.base_budget A r sound
  have g := K.graph_fees r
  have u := K.u_cost r
  have cost : Fintype.card V * (2022 * (4 * (5 * K.C.card + 9))) +
      Fintype.card V * (5 * 2022) + 2022 * ((36 * K.C.card + 4) * Fintype.card V) =
      (113232 * K.C.card + 90990) * Fintype.card V := by ring
  rw [K.pair_kept r A,← Nat.cast_mul]
  have e : (113232 * (K.C.card : ℤ) + 90990) * Fintype.card V =
      (((113232 * K.C.card + 90990) * Fintype.card V : ℕ) : ℤ) := by push_cast; rfl
  rw [e]
  omega


theorem low_pair (z w : V) : -3276 ≤ K.pair r.c r.b z w := by
  have a := (r.c_limits (K.key z w)).1
  have b := r.b_max (K.key z w)
  unfold pair
  split_ifs <;> omega

theorem rectangle (s t : Finset V) :
    -(3276 : ℤ) * s.card * t.card ≤ ∑ z ∈ s, ∑ w ∈ t, K.pair r.c r.b z w := by
  calc
    _ = ∑ _ ∈ s, ∑ _ ∈ t, -(3276 : ℤ) := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun z _ => sum_le_sum fun w _ => K.low_pair r z w

theorem restore :
    (∑ z ∈ K.people A, ∑ w ∈ K.people A, K.pair r.c r.b z w) ≤
    (∑ z ∈ univ \ K.C, ∑ w ∈ univ \ K.C, K.pair r.c r.b z w) +
      (157248 : ℤ) * K.C.card * Fintype.card V := by
  let s := K.people A
  let t := univ \ K.C
  let f := K.pair r.c r.b
  have sub : s ⊆ t := K.people_outside A
  have a := sum_sdiff (f := fun z => ∑ w ∈ t, f z w) sub
  have b := sum_congr (rfl : s = s) fun z _ => sum_sdiff (f := f z) sub
  rw [sum_add_distrib] at b
  have left : ((t \ s).card : ℤ) * t.card ≤ 24 * (K.C.card : ℤ) * Fintype.card V := by
    exact_mod_cast Nat.mul_le_mul (K.absent A) (card_le_univ t)
  have right : (s.card : ℤ) * (t \ s).card ≤ 24 * (K.C.card : ℤ) * Fintype.card V := by
    rw [mul_comm (s.card : ℤ)]
    exact_mod_cast Nat.mul_le_mul (K.absent A) (card_le_univ s)
  change (∑ z ∈ s, ∑ w ∈ s, f z w) ≤ (∑ z ∈ t, ∑ w ∈ t, f z w) +
    (157248 : ℤ) * K.C.card * Fintype.card V
  have l := K.rectangle r (t \ s) t
  have h := K.rectangle r s (t \ s)
  unfold f at *
  linarith

/-- The finite form of (7). The pair domain and `U` use all
vertices outside `C`, including each of the dropped parents. -/
theorem precise (sound : r.Sound) :
    -(270480 * (K.C.card : ℤ) + 90990) * Fintype.card V ≤ K.delta r.c r.b r.u := by
  obtain ⟨D⟩ := K.allocate
  have a := K.restore r D
  have b := K.net r D sound
  unfold delta
  linarith

theorem score (sound : r.Sound) :
    -(300000 : ℤ) * ((K.C.card : ℤ) + 1) * (Fintype.card V : ℤ) ≤ K.delta r.c r.b r.u := by
  apply le_trans _ (K.precise r sound)
  exact mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _)

/-- Ready for the three free positions of a four-clique term in (9). -/
theorem score_full (sound : r.Sound) :
    -(300000 : ℤ) * ((K.C.card : ℤ) + 1) * (Fintype.card V : ℤ) ≤
      ∑ z ∈ univ \ K.C, ∑ w ∈ univ \ K.C, K.pair r.c r.full z w := by
  rw [← K.delta_eq]
  exact K.score r sound

end Erdos917.Critical.Frame

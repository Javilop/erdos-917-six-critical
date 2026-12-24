import SignTests

/- Independent signatures for the sign reduction and the two final thresholds. -/
namespace SignAudit
open Erdos917 Erdos917.Critical Erdos917.Sweep Finset Filter
open scoped Classical
set_option autoImplicit false
variable {V : Type} [Fintype V] {G : Critical V} (K : G.Frame)

theorem tableB (i j : ℕ) (hi : i < 256) (hj : j < 256) :
    (fee matrixB i j : ℤ) = 8192 + amount .B (contents inventory i) (contents inventory j)
      + amount .B (contents inventory j) (contents inventory i) :=
  matrixB_ok i j hi hj

theorem tableC (i j : ℕ) (hi : i < 256) (hj : j < 256) :
    (fee matrixC i j : ℤ) = 8192 + amount .C (contents inventory i) (contents inventory j)
      + amount .C (contents inventory j) (contents inventory i) :=
  matrixC_ok i j hi hj

theorem threshold (d : Sheet) (m p q i j : ℕ) (h : batch d m q 0 dim = true)
    (hi : i < dim) (hj : j < dim) : 81 * 8192 ≤ scalar d m p q i j :=
  lower_bound p h hi hj

theorem encoding (A : Shape) (ha : A.Valid) :
    ∃ i, i < 1296 ∧ ∀ p, decode sheet inventory i p = (pad A p).map serial :=
  complete_sheet headAt_covers A ha

theorem completion (A : Shape) (ha : A.Valid) :
    ∃ q, q < 16 ∧ ∀ i, ((atIndex A i).filter fun k => flag q k = true).card = A.extra i :=
  Erdos917.Sweep.completion A ha

theorem gainSum (A B : Shape) (r : Row) (p q : ℕ)
    (ha : A.Valid) (hb : B.Valid) (fp : Fits A p) (fq : Fits B q) :
    (pad A p).total (fun x => (pad B q).total (gain r x)) = A.bill B r :=
  pad_bill A B r ha hb fp fq

theorem finite (r : Row) (A B : Shape)
    (ha : 2 ≤ A.S.card ∧ A.T ⊆ A.S ∧ (A.S.card = 2 → A.T = ∅) ∧ A.L ⊆ A.S \ A.T ∧
      (∀ k, k ∈ A.L ↔ A.idx k ≠ k) ∧
      (∀ j, j ∉ A.S → ((A.S \ A.T).filter fun k => k ∈ A.L → A.idx k = j).Nonempty) ∧
      ∀ i, A.extra i ≤ A.contacts i) (hb : B.Valid) :
    0 ≤ A.bill B r + B.bill A r :=
  r.sound A B ha hb

theorem actual (r : Row) :
    -(270480 * (K.C.card : ℤ) + 90990) * Fintype.card V ≤
      (∑ z ∈ univ \ K.C, ∑ w ∈ univ \ K.C, K.pair r.c r.b z w) - (r.u : ℤ) * K.U :=
  K.precise_checked r

theorem raw (adj : V → V → Prop)
    (sym : ∀ {i j}, adj i j → adj j i)
    (loops : ∀ i, ¬ adj i i)
    (bad : ∀ f : V → Fin 5, ∃ i j, adj i j ∧ f i = f j)
    (del : ∀ {x y}, adj x y → ∃ f : V → Fin 5,
      ∀ {i j}, adj i j → f i = f j → (i=x ∧ j=y) ∨ (i=y ∧ j=x))
    (v : Fin 4 → V) (C : Finset V)
    (clique : ∀ ⦃i j⦄, i ≠ j → adj (v i) (v j))
    (root : ∀ i, v i ∈ C)
    (many : ∀ j, 20 ≤ #{x | x ∉ C ∧ adj x (v j)})
    (joint : ∀ ⦃j x y⦄, x ∉ C → adj x (v j) → y ∉ C → adj y (v j) → x ≠ y →
      ∃ t, (∀ i, t ≠ v i) ∧ adj x t ∧ adj y t ∧ ∀ i, i ≠ j → adj t (v i))
    (r : Row) :
    let S := fun z => univ.filter fun i => ¬adj z (v i)
    let key := fun z w => 100 * (S z).card + 10 * (S w).card + (S z ∩ S w).card
    (-(270480 * (C.card : ℤ) + 90990) * Fintype.card V ≤
      ∑ z ∈ univ \ C, ∑ w ∈ univ \ C,
        if (S z).card ≤ (S w).card then
          r.c (key z w) - (if adj z w then (r.full (key z w) : ℤ) else 0)
        else 0) :=
  @Erdos917.direct_four_checked V _ adj (@sym) loops bad (@del) v C (@clique) root many (@joint) r

theorem localLoss :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ η : ℝ, 0 < η → η < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ H : Critical (Fin n), ∃ E : Finset (Idx → Fin n),
      (E.card : ℝ) ≤ D * η * (n : ℝ)^4 ∧
      ∀ v ∉ E, H.Anchor v → ∃ L : H.Frame, L.v = v ∧ (L.C.card : ℝ) ≤ 4 * η * n + 4 ∧
        ∀ r : Row, -(270480 * (L.C.card : ℤ) + 90990) * n ≤ L.delta r.c r.b r.u :=
  local_uniform_checked

theorem graph
    (factors : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 153 500) :
    limsup (fun n : ℕ => (maximumSix n : ℝ) / (n : ℝ)^2) atTop ≤ 153 / 500 :=
  graph_limsup_checked factors test

theorem strict
    (factors : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 153 500) :
    limsup (fun n : ℕ => (strictMaximum n : ℝ) / (n : ℝ)^2) atTop ≤ 153 / 500 :=
  strict_limsup_checked factors test

theorem sharper
    (factors : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 478081446189 1562500000000) :
    limsup (fun n : ℕ => (f6 n : ℝ) / (n : ℝ)^2) atTop ≤ 478081446189 / 1562500000000 ∧
    ∀ᶠ n : ℕ in atTop, 500 * f6 n < 153 * n^2 :=
  data_maximum_checked factors test

theorem pointwise
    (factors : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 478081446189 1562500000000) :
    limsup (fun n : ℕ => (maximumSix n : ℝ) / (n : ℝ)^2) atTop ≤
      478081446189 / 1562500000000 ∧
    ∀ᶠ n : ℕ in atTop, ∀ H : SimpleGraph (Fin n),
      (H.chromaticNumber = 6 ∧ ∀ e ∈ H.edgeSet,
        (H.deleteEdges {e}).chromaticNumber < H.chromaticNumber) →
      500 * H.edgeSet.ncard < 153 * n^2 :=
  graph_maximum_checked factors test

end SignAudit

#print axioms Erdos917.Sweep.base_value
#print axioms Erdos917.Sweep.base_pos
#print axioms Erdos917.Sweep.base_pow
#print axioms Erdos917.Sweep.tail_step
#print axioms Erdos917.Sweep.decomposition
#print axioms Erdos917.Sweep.lane_tail
#print axioms Erdos917.Sweep.lane_lt
#print axioms Erdos917.Sweep.lane_add
#print axioms Erdos917.Sweep.lane_mul
#print axioms Erdos917.Sweep.repeated_eq
#print axioms Erdos917.Sweep.copies_eq
#print axioms Erdos917.Sweep.repeated_lane
#print axioms Erdos917.Sweep.copies_one
#print axioms Erdos917.Sweep.constant_lane
#print axioms Erdos917.Sweep.lane_and
#print axioms Erdos917.Sweep.lane_xor
#print axioms Erdos917.Sweep.code_mod
#print axioms Erdos917.Sweep.code_lt
#print axioms Erdos917.Sweep.spread_zero
#print axioms Erdos917.Sweep.spread_shift
#print axioms Erdos917.Sweep.same_lane
#print axioms Erdos917.Sweep.guard_sound
#print axioms Erdos917.Sweep.clash_iff
#print axioms Erdos917.Sweep.residual_eq
#print axioms Erdos917.Sweep.large_tally
#print axioms Erdos917.Sweep.small_tally
#print axioms Erdos917.Sweep.spare_tally
#print axioms Erdos917.Sweep.bill_expansion
#print axioms Erdos917.Sweep.index_same
#print axioms Erdos917.Sweep.slot_count
#print axioms Erdos917.Sweep.flags
#print axioms Erdos917.Sweep.completion
#print axioms Erdos917.Sweep.sum_contacts
#print axioms Erdos917.Sweep.pad_tally
#print axioms Erdos917.Sweep.pad_bill
#print axioms Erdos917.Sweep.mask_lt
#print axioms Erdos917.Sweep.pop_mask
#print axioms Erdos917.Sweep.mask_inter
#print axioms Erdos917.Sweep.mask_nonempty
#print axioms Erdos917.Sweep.overlap
#print axioms Erdos917.Sweep.four_indices
#print axioms Erdos917.Sweep.nibble
#print axioms Erdos917.Sweep.pivot_read
#print axioms Erdos917.Sweep.any_four
#print axioms Erdos917.Sweep.blocked_iff
#print axioms Erdos917.Sweep.singleton_eq
#print axioms Erdos917.Sweep.amount_large
#print axioms Erdos917.Sweep.amount_eq
#print axioms Erdos917.Sweep.run_spec
#print axioms Erdos917.Sweep.covers
#print axioms Erdos917.Sweep.Covers.join
#print axioms Erdos917.Sweep.matrix_ok
#print axioms Erdos917.Sweep.Nine.bound
#print axioms Erdos917.Sweep.Nine.four_lane
#print axioms Erdos917.Sweep.Nine.lane_nsum
#print axioms Erdos917.Sweep.Nine.cast_nsum
#print axioms Erdos917.Sweep.count_le
#print axioms Erdos917.Sweep.multiplicity_lane
#print axioms Erdos917.Sweep.fee_le
#print axioms Erdos917.Sweep.subtotal_full
#print axioms Erdos917.Sweep.subtotal_le
#print axioms Erdos917.Sweep.subtotal_next
#print axioms Erdos917.Sweep.row_lane
#print axioms Erdos917.Sweep.bank_row
#print axioms Erdos917.Sweep.lookup_lane
#print axioms Erdos917.Sweep.both_spec
#print axioms Erdos917.Sweep.two_spec
#print axioms Erdos917.Sweep.three_spec
#print axioms Erdos917.Sweep.complete_spec
#print axioms Erdos917.Sweep.batch_spec
#print axioms Erdos917.Sweep.pass_spec
#print axioms Erdos917.Sweep.scalar_le
#print axioms Erdos917.Sweep.scalar_lane
#print axioms Erdos917.Sweep.lower_bound
#print axioms Erdos917.Sweep.Nine.map_total
#print axioms Erdos917.Sweep.Nine.total_add
#print axioms Erdos917.Sweep.Nine.total_const
#print axioms Erdos917.Sweep.Nine.total_sum
#print axioms Erdos917.Sweep.Nine.total_comm
#print axioms Erdos917.Sweep.scalar_value
#print axioms Erdos917.Sweep.expense_eq
#print axioms Erdos917.Sweep.sweep_sound
#print axioms Erdos917.Sweep.choice_lt
#print axioms Erdos917.Sweep.number_lt
#print axioms Erdos917.Sweep.extract
#print axioms Erdos917.Sweep.choice_present
#print axioms Erdos917.Sweep.slot_present
#print axioms Erdos917.Sweep.choice_used
#print axioms Erdos917.Sweep.choice_used_eq
#print axioms Erdos917.Sweep.choice_touch
#print axioms Erdos917.Sweep.choice_parent
#print axioms Erdos917.Sweep.header_eq
#print axioms Erdos917.Sweep.bare_valid
#print axioms Erdos917.Sweep.bare_pad
#print axioms Erdos917.Sweep.sameCell_true
#print axioms Erdos917.Sweep.gate_valid
#print axioms Erdos917.Sweep.active_valid
#print axioms Erdos917.Sweep.mem_fixed
#print axioms Erdos917.Sweep.all_fixed
#print axioms Erdos917.Sweep.computed_eq
#print axioms Erdos917.Sweep.label_spec
#print axioms Erdos917.Sweep.header_spec
#print axioms Erdos917.Sweep.complete_sheet
#print axioms Erdos917.Sweep.headAt0
#print axioms Erdos917.Sweep.headAt216
#print axioms Erdos917.Sweep.headAt432
#print axioms Erdos917.Sweep.headAt648
#print axioms Erdos917.Sweep.headAt864
#print axioms Erdos917.Sweep.headAt1080
#print axioms Erdos917.Sweep.headAt_covers
#print axioms Erdos917.Sweep.lineB0
#print axioms Erdos917.Sweep.lineB16
#print axioms Erdos917.Sweep.lineB32
#print axioms Erdos917.Sweep.lineB48
#print axioms Erdos917.Sweep.lineB64
#print axioms Erdos917.Sweep.lineB80
#print axioms Erdos917.Sweep.lineB96
#print axioms Erdos917.Sweep.lineB112
#print axioms Erdos917.Sweep.lineB128
#print axioms Erdos917.Sweep.lineB144
#print axioms Erdos917.Sweep.lineB160
#print axioms Erdos917.Sweep.lineB176
#print axioms Erdos917.Sweep.lineB192
#print axioms Erdos917.Sweep.lineB208
#print axioms Erdos917.Sweep.lineB224
#print axioms Erdos917.Sweep.lineB240
#print axioms Erdos917.Sweep.lineB_covers
#print axioms Erdos917.Sweep.matrixB_ok
#print axioms Erdos917.Sweep.lineC0
#print axioms Erdos917.Sweep.lineC16
#print axioms Erdos917.Sweep.lineC32
#print axioms Erdos917.Sweep.lineC48
#print axioms Erdos917.Sweep.lineC64
#print axioms Erdos917.Sweep.lineC80
#print axioms Erdos917.Sweep.lineC96
#print axioms Erdos917.Sweep.lineC112
#print axioms Erdos917.Sweep.lineC128
#print axioms Erdos917.Sweep.lineC144
#print axioms Erdos917.Sweep.lineC160
#print axioms Erdos917.Sweep.lineC176
#print axioms Erdos917.Sweep.lineC192
#print axioms Erdos917.Sweep.lineC208
#print axioms Erdos917.Sweep.lineC224
#print axioms Erdos917.Sweep.lineC240
#print axioms Erdos917.Sweep.lineC_covers
#print axioms Erdos917.Sweep.matrixC_ok
#print axioms Erdos917.Sweep.blockB0
#print axioms Erdos917.Sweep.blockB1
#print axioms Erdos917.Sweep.blockB2
#print axioms Erdos917.Sweep.blockB3
#print axioms Erdos917.Sweep.blockB4
#print axioms Erdos917.Sweep.blockB5
#print axioms Erdos917.Sweep.blockB6
#print axioms Erdos917.Sweep.blockB7
#print axioms Erdos917.Sweep.blockB8
#print axioms Erdos917.Sweep.blockB9
#print axioms Erdos917.Sweep.blockB10
#print axioms Erdos917.Sweep.blockB11
#print axioms Erdos917.Sweep.blockB12
#print axioms Erdos917.Sweep.blockB13
#print axioms Erdos917.Sweep.blockB14
#print axioms Erdos917.Sweep.blockB15
#print axioms Erdos917.Sweep.sweepB
#print axioms Erdos917.Sweep.blockC0
#print axioms Erdos917.Sweep.blockC1
#print axioms Erdos917.Sweep.blockC2
#print axioms Erdos917.Sweep.blockC3
#print axioms Erdos917.Sweep.blockC4
#print axioms Erdos917.Sweep.blockC5
#print axioms Erdos917.Sweep.blockC6
#print axioms Erdos917.Sweep.blockC7
#print axioms Erdos917.Sweep.blockC8
#print axioms Erdos917.Sweep.blockC9
#print axioms Erdos917.Sweep.blockC10
#print axioms Erdos917.Sweep.blockC11
#print axioms Erdos917.Sweep.blockC12
#print axioms Erdos917.Sweep.blockC13
#print axioms Erdos917.Sweep.blockC14
#print axioms Erdos917.Sweep.blockC15
#print axioms Erdos917.Sweep.sweepC
#print axioms Erdos917.Critical.Row.sound
#print axioms Erdos917.direct_four_checked
#print axioms Erdos917.Critical.Frame.precise_checked
#print axioms Erdos917.Critical.local_uniform_checked
#print axioms Erdos917.Critical.graph_limsup_checked
#print axioms Erdos917.Critical.strict_limsup_checked
#print axioms Erdos917.Critical.data_maximum_checked
#print axioms Erdos917.Critical.graph_maximum_checked
#print axioms Erdos917.Sweep.Tests.wrong_row
#print axioms Erdos917.Sweep.Tests.change_B
#print axioms Erdos917.Sweep.Tests.change_C
#print axioms Erdos917.Sweep.Tests.erase_parent
#print axioms Erdos917.Sweep.Tests.replace_spare
#print axioms Erdos917.Sweep.Tests.change_pivot
#print axioms Erdos917.Sweep.Tests.exact_threshold
#print axioms Erdos917.Sweep.Tests.bad_first
#print axioms Erdos917.Sweep.Tests.bad_last
#print axioms Erdos917.Sweep.Tests.zero_prices
#print axioms SignAudit.tableB
#print axioms SignAudit.tableC
#print axioms SignAudit.threshold
#print axioms SignAudit.encoding
#print axioms SignAudit.completion
#print axioms SignAudit.gainSum
#print axioms SignAudit.finite
#print axioms SignAudit.actual
#print axioms SignAudit.raw
#print axioms SignAudit.localLoss
#print axioms SignAudit.graph
#print axioms SignAudit.strict
#print axioms SignAudit.sharper
#print axioms SignAudit.pointwise

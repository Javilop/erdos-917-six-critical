import SevenGraph

/- Independently restated interfaces for the sampling, signs, scaling and conclusion. -/
namespace SevenAudit
open Erdos917 Erdos917.Critical Finset Filter
open scoped Classical
set_option autoImplicit false

theorem collisions {V : Type} [Fintype V] :
    (∑ u : Word V, hit (¬ Function.Injective u)) ≤ 21 * (Fintype.card V : ℝ)^6 :=
  collision_bound (V := V)

theorem edges {V : Type} [Fintype V] [LinearOrder V] (G : Critical V) :
    (∑ u : Word V, G.edgeTerm u) = (G.edgeCount : ℝ) * (Fintype.card V : ℝ)^5 :=
  G.total_edges

theorem omissions {V : Type} [Fintype V] (G : Critical V) :
    (∑ u, hit (G.excluded u)) ≤ 21 * (Fintype.card V : ℝ)^6 +
      5040 * ((G.fives.card : ℝ) * (Fintype.card V : ℝ)^2 + (G.joins.card : ℝ)) :=
  G.excluded_total

theorem sign {V : Type} [Fintype V] (G : Critical V) :
    0 ≤ ∑ u : Word V, G.evaluate triangleScore u :=
  G.triangle_total

theorem gate {V : Type} [Fintype V] (G : Critical V) (a b c x y z w : V) :
    G.evaluate triangleScore ![a,b,c,x,y,z,w] =
      hit (G.Triangle a b c) * G.localT a b c x y *
        hit (z ∈ G.Y b a c ∧ w ∈ G.Y a b c ∧ G.adj z w) :=
  G.triangle_tuple a b c x y z w

theorem ldl (Q : RawBlock) (table : Q.HasLDL) :
    ∀ v, 0 ≤ bilinear Q.matrix v v :=
  Q.psd_of_ldl table

theorem blocks {V : Type} [Fintype V] (G : Critical V) (Q : Fin 57 → SevenBlock)
    (tables : ∀ i, (Q i).PSD) :
    0 ≤ ∑ u : Word V, ∑ i, (Q i).value (G.diagram u) :=
  G.all_blocks Q tables

theorem row {V : Type} [Fintype V] (G : Critical V) (r : Row) (j b : ℕ) (h : r.Sound) :
    -(306552 * G.samplingError b) ≤ ∑ u : Word V, fourScore r j (G.diagram u) :=
  G.four_total r j h b

theorem weights {V : Type} [Fintype V] (G : Critical V) (Q : Blocks)
    (B : Row.B.Sound) (C : Row.C.Sound) (tables : ∀ i, (Q i).PSD) (b : ℕ) :
    -(2784602576897145264 * G.samplingError b) ≤ ∑ u, G.evaluate (fullScore Q) u :=
  G.full_total Q B C tables b

theorem reordering {V : Type} [Fintype V] (A : Word V → ℝ) :
    (∑ u, orbitScore A u) = (∑ u, A u) / (2 * 100000000000000) :=
  orbit_total A

theorem denominator (Q : Tables) (p : Pattern 7) :
    (numerator Q p : ℝ) / (42 * 5040 * 100000000000000) =
      patternEdges p / 42 +
      (∑ σ : Order7, fullScore (fun i => (Q i).read) (relabel p σ) Eq) /
        (2 * 100000000000000 * 5040) :=
  normalized Q p

theorem integer (test : IntegerCheck dataRaw 153 500) :
    VerifiedOnSeven (fullScore dataBlocks) ((153 : ℤ) / ((500 : ℤ) : ℝ)) :=
  data_test (b := 500) (a := 153) (by decide) test

theorem effective (B : Row.B.Sound) (C : Row.C.Sound)
    (tables : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 153 500) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, ∀ G : Critical (Fin n), ∀ b : ℕ,
      (G.edgeCount : ℝ) * (n : ℝ)^5 ≤ (153 / 500) * (n : ℝ)^7 +
        R * (((b : ℝ) + 1) * (n : ℝ)^6 + ((G.exceptional b).card : ℝ) * (n : ℝ)^3) :=
  paper_effective B C tables test

theorem graphClass {V : Type} (G : Critical V) :
    G.asGraph.chromaticNumber = 6 ∧ ∀ e ∈ G.asGraph.edgeSet,
      (G.asGraph.deleteEdges {e}).chromaticNumber < G.asGraph.chromaticNumber :=
  G.asGraph_six

theorem extrema (n : ℕ) :
    {m | ∃ G : Critical (Fin n), G.edgeCount = m} =
      {m | ∃ H : SimpleGraph (Fin n), Six H ∧ H.edgeSet.ncard = m} :=
  attainable_eq n

theorem emptyOrder (n : ℕ) :
    (∃ G : Critical (Fin n), G.edgeCount = f6 n) ∨ f6 n = 0 :=
  attained_or_zero n

theorem paper (B : Row.B.Sound) (C : Row.C.Sound)
    (tables : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 153 500) :
    limsup (fun n : ℕ => (f6 n : ℝ) / (n : ℝ)^2) atTop ≤ 153 / 500 :=
  paper_limsup B C tables test

theorem graph (B : Row.B.Sound) (C : Row.C.Sound)
    (tables : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 153 500) :
    limsup (fun n : ℕ => (maximumSix n : ℝ) / (n : ℝ)^2) atTop ≤ 153 / 500 :=
  graph_limsup B C tables test

theorem stricter (B : Row.B.Sound) (C : Row.C.Sound)
    (tables : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 153 500) :
    limsup (fun n : ℕ => (strictMaximum n : ℝ) / (n : ℝ)^2) atTop ≤ 153 / 500 :=
  strict_limsup B C tables test

theorem sharp (B : Row.B.Sound) (C : Row.C.Sound)
    (tables : ∀ i, (dataRaw i).HasLDL)
    (test : IntegerCheck dataRaw 478081446189 1562500000000) :
    limsup (fun n : ℕ => (f6 n : ℝ) / (n : ℝ)^2) atTop ≤ 478081446189 / 1562500000000 ∧
    ∀ᶠ n : ℕ in atTop, 500 * f6 n < 153 * n^2 :=
  data_maximum B C tables test

theorem edgeMean {n : ℕ} (G : Critical (Fin n)) (h : 7 ≤ n) :
    orderedMean G.edgeTerm = (G.edgeCount : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
  G.distinct_edges h

theorem distinctOrbit {V : Type} [Fintype V] (f : Word V → ℝ) :
    orderedSum (orbitScore f) = orderedSum f / (2 * 100000000000000) :=
  ordered_orbit f

theorem orderedErrors (B : Row.B.Sound) (C : Row.C.Sound)
    (tables : ∀ i, (dataRaw i).HasLDL) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Critical (Fin n),
      -ε ≤ orderedMean (G.evaluate (fullScore dataBlocks)) ∧
      orderedMean (fun u => hit (G.excluded u)) ≤ ε :=
  ordered_limits B C tables ε he

theorem distinctBound (B : Row.B.Sound) (C : Row.C.Sound)
    (tables : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 153 500)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Critical (Fin n),
      (G.edgeCount : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 153 / 500 + ε :=
  paper_ordered B C tables test ε he

end SevenAudit

#print axioms Erdos917.Critical.signed_triangle
#print axioms Erdos917.Critical.Frame.score_full
#print axioms Erdos917.Critical.five_count
#print axioms Erdos917.Critical.join_count
#print axioms Erdos917.Critical.typical
#print axioms Erdos917.Critical.order_card
#print axioms Erdos917.Critical.pair_card
#print axioms Erdos917.Critical.hit_eq
#print axioms Erdos917.Critical.hit_nonneg
#print axioms Erdos917.Critical.hit_le_one
#print axioms Erdos917.Critical.hit_card
#print axioms Erdos917.Critical.hit_exists
#print axioms Erdos917.Critical.hit_or
#print axioms Erdos917.Critical.reorder_apply
#print axioms Erdos917.Critical.move_two
#print axioms Erdos917.Critical.word_card
#print axioms Erdos917.Critical.sum_two
#print axioms Erdos917.Critical.collision_bound
#print axioms Erdos917.Critical.edgeCount_bound
#print axioms Erdos917.Critical.double_edges
#print axioms Erdos917.Critical.edgeTerm_upper
#print axioms Erdos917.Critical.total_edges
#print axioms Erdos917.Critical.error_nonneg
#print axioms Erdos917.Critical.first_five_total
#print axioms Erdos917.Critical.banned_total
#print axioms Erdos917.Critical.excluded_total
#print axioms Erdos917.Critical.excluded_error
#print axioms Erdos917.Critical.orbit_upper
#print axioms Erdos917.Critical.orbit_total
#print axioms Erdos917.Critical.pointwise_test
#print axioms Erdos917.Critical.averaged_test
#print axioms Erdos917.Critical.finite_to_effective
#print axioms Erdos917.Critical.bounded_score
#print axioms Erdos917.Critical.splitFour_root
#print axioms Erdos917.Critical.diagram_root
#print axioms Erdos917.Critical.diagram_ban
#print axioms Erdos917.Critical.pattern_test
#print axioms Erdos917.Critical.form_left
#print axioms Erdos917.Critical.form_right
#print axioms Erdos917.Critical.SevenBlock.split_value
#print axioms Erdos917.Critical.SevenBlock.conditional
#print axioms Erdos917.Critical.SevenBlock.total
#print axioms Erdos917.Critical.all_blocks
#print axioms Erdos917.Critical.sevenfold
#print axioms Erdos917.Critical.triX_iff
#print axioms Erdos917.Critical.triY_iff
#print axioms Erdos917.Critical.triangle_tuple
#print axioms Erdos917.Critical.missing_total
#print axioms Erdos917.Critical.localD_total
#print axioms Erdos917.Critical.localL_total
#print axioms Erdos917.Critical.localT_total
#print axioms Erdos917.Critical.triangle_total
#print axioms Erdos917.Critical.mask_floor
#print axioms Erdos917.Critical.rectangle_floor
#print axioms Erdos917.Critical.fourMask_eq
#print axioms Erdos917.Critical.fourScore_split
#print axioms Erdos917.Critical.outside_value
#print axioms Erdos917.Critical.outside_total
#print axioms Erdos917.Critical.restored_pairs
#print axioms Erdos917.Critical.selector_limits
#print axioms Erdos917.Critical.sum_by_anchor
#print axioms Erdos917.Critical.anchored_floor
#print axioms Erdos917.Critical.four_total
#print axioms Erdos917.Critical.attainable_bounded
#print axioms Erdos917.Critical.attained_or_zero
#print axioms Erdos917.Critical.edge_le_f6
#print axioms Erdos917.Critical.error_small
#print axioms Erdos917.Critical.eventual_edges
#print axioms Erdos917.Critical.eventual_f6
#print axioms Erdos917.Critical.effective_limsup
#print axioms Erdos917.Critical.full_total
#print axioms Erdos917.Critical.uniform_certificate
#print axioms Erdos917.Critical.certificate_limsup
#print axioms Erdos917.Critical.section_five
#print axioms Erdos917.Critical.exact_maximum
#print axioms Erdos917.Critical.RawBlock.signedUnit_absent
#print axioms Erdos917.Critical.RawBlock.signedUnit_present
#print axioms Erdos917.Critical.RawBlock.entry_eq
#print axioms Erdos917.Critical.RawBlock.read_value
#print axioms Erdos917.Critical.bit_count
#print axioms Erdos917.Critical.decode_all
#print axioms Erdos917.Critical.cast_hitZ
#print axioms Erdos917.Critical.cast_fourZ
#print axioms Erdos917.Critical.cast_triangleZ
#print axioms Erdos917.Critical.RawBlock.cast_signZ
#print axioms Erdos917.Critical.RawBlock.cast_entryZ
#print axioms Erdos917.Critical.RawBlock.cast_valueZ
#print axioms Erdos917.Critical.cast_scoreZ
#print axioms Erdos917.Critical.normalized
#print axioms Erdos917.Critical.integer_to_seven
#print axioms Erdos917.Critical.form_squares
#print axioms Erdos917.Critical.RawBlock.psd_of_ldl
#print axioms Erdos917.Critical.data_psd
#print axioms Erdos917.Critical.data_test
#print axioms Erdos917.Critical.paper_effective
#print axioms Erdos917.Critical.paper_limsup
#print axioms Erdos917.Critical.data_maximum
#print axioms Erdos917.Critical.move_values
#print axioms Erdos917.Critical.hit_complement
#print axioms Erdos917.Critical.pair_uniform
#print axioms Erdos917.Critical.pair_total
#print axioms Erdos917.Critical.pair_count
#print axioms Erdos917.Critical.count_positive
#print axioms Erdos917.Critical.ordered_edges
#print axioms Erdos917.Critical.distinct_edges
#print axioms Erdos917.Critical.count_partition
#print axioms Erdos917.Critical.count_lower
#print axioms Erdos917.Critical.ordered_loss
#print axioms Erdos917.Critical.ordered_orbit
#print axioms Erdos917.Critical.ordered_excluded
#print axioms Erdos917.Critical.ordered_test
#print axioms Erdos917.Critical.ordered_total
#print axioms Erdos917.Critical.ordered_limits
#print axioms Erdos917.Critical.paper_ordered
#print axioms Erdos917.Critical.six_colors
#print axioms Erdos917.Critical.below_six
#print axioms Erdos917.Critical.six_colorable
#print axioms Erdos917.Critical.asGraph_six
#print axioms Erdos917.Critical.edges_agree
#print axioms Erdos917.Critical.attainable_eq
#print axioms Erdos917.Critical.maximum_eq
#print axioms Erdos917.Critical.graph_limsup
#print axioms Erdos917.Critical.strict_le
#print axioms Erdos917.Critical.strict_limsup
#print axioms SevenAudit.collisions
#print axioms SevenAudit.edges
#print axioms SevenAudit.omissions
#print axioms SevenAudit.sign
#print axioms SevenAudit.gate
#print axioms SevenAudit.ldl
#print axioms SevenAudit.blocks
#print axioms SevenAudit.row
#print axioms SevenAudit.weights
#print axioms SevenAudit.reordering
#print axioms SevenAudit.denominator
#print axioms SevenAudit.integer
#print axioms SevenAudit.effective
#print axioms SevenAudit.graphClass
#print axioms SevenAudit.extrema
#print axioms SevenAudit.emptyOrder
#print axioms SevenAudit.paper
#print axioms SevenAudit.graph
#print axioms SevenAudit.stricter
#print axioms SevenAudit.sharp
#print axioms SevenAudit.edgeMean
#print axioms SevenAudit.distinctOrbit
#print axioms SevenAudit.orderedErrors
#print axioms SevenAudit.distinctBound

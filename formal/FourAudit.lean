import FourBound

/- Independent statements for the local graph reduction and the counting corollary. -/
namespace FourAudit
open Erdos917 Erdos917.Critical Finset
open scoped Classical
set_option autoImplicit false
variable {V : Type} [Fintype V] {G : Critical V} (K : G.Frame)
variable {x y z w : V} {i j k l : Idx} (r : Row)

theorem roots (a : Idx) : 20 ≤ #{u | u ∉ K.C ∧ G.adj u (K.v a)} :=
  K.many a

theorem common (hx : x ∉ K.C) (ex : G.adj x (K.v j))
    (hy : y ∉ K.C) (ey : G.adj y (K.v j)) (ne : x ≠ y) :
    ∃ t, (∀ a, t ≠ K.v a) ∧ G.adj x t ∧ G.adj y t ∧ ∀ a, a ≠ j → G.adj t (K.v a) :=
  K.joint hx ex hy ey ne

theorem colours (hx : K.Pivot x j) (hy : K.Pivot y j) (ne : y ≠ x) :
    ∃ i ∈ K.S y, K.paint x j y = K.paint x j (K.v i) :=
  K.palette hx hy ne

theorem untouched (hz : z ∉ K.C) (hs : (K.S z).card < 4) :
    (K.T z).card < (K.S z).card :=
  K.short hz hs

theorem first (hx : x ∈ K.Y i) (ne : i ≠ j) :
    i ∈ K.T (K.spot x j i) ∧ K.links i (K.spot x j i) = {x} :=
  K.first_witness hx ne

theorem distinct (ne : i ≠ j) : Set.InjOn (fun x => K.spot x j i) ↑(K.Y i) :=
  K.first_injection ne

theorem independence (p : K.Parent y k i) (q : K.Parent z k l) : ¬G.adj y z :=
  K.same_label p q

theorem chosen (p : K.Picks x k i z) :
    G.adj x z ∧ K.paint x (Frame.cycle k i) z = K.paint x (Frame.cycle k i) (K.v k) ∧
    (∀ a, z ≠ K.v a) ∧ k ∈ K.S z \ K.T z :=
  K.picks_spec p

theorem second (p : K.Picks x k i z) (q : K.Picks y k l z) : x = y :=
  K.second_injection p q

theorem centre (p : K.Picks x k i z) (out : z ∉ K.C) : K.Large z ∧ ¬K.IsParent z :=
  K.picks_centre p out

theorem dropped : K.dropped.card ≤ 4 * K.C.card :=
  K.dropped_bound

theorem budget (hz : K.Centre z) : (K.avoid z).card ≤ 9 :=
  K.avoid_nine hz

theorem both (hz : K.Centre z) (hw : K.Centre w) :
    ∃ x, K.Pivot x j ∧ x ∉ K.avoid z ∧ x ∉ K.avoid w :=
  K.simultaneous hz hw j

theorem available (hz : K.Centre z) (hj : j ∉ K.S z) :
    ((K.S z \ K.T z).filter fun k => k ∈ K.L z → K.idx z k = j).Nonempty :=
  K.nonempty_R hz hj

theorem forced (hy : y ∈ K.kept) (hf : K.Forces y j k) (hx : K.Pivot x j)
    (safe : x ∉ K.avoid (K.owner y)) : K.paint x j y = K.paint x j (K.v k) :=
  K.forced_colour hy hf hx safe

theorem clash (hy : y ∈ K.kept) (hw : w ∈ K.kept)
    (a : K.Forces y j k) (b : K.Forces w j k) : ¬G.adj y w :=
  K.common_pivot hy hw a b

theorem ownDeletion (hz : K.Centre z) (hl : k ∈ K.L z) (hw : w ∈ K.kept)
    (ne : z ≠ K.owner w) (hf : K.Forces w (Frame.cycle k (K.idx z k)) k) : ¬G.adj z w :=
  K.particular hz hl hw ne hf

theorem specialParent (h : K.Special z k) (hw : w ∈ K.kept) (p : K.Parent w k i)
    (ne : z ≠ K.owner w) : ¬G.adj z w :=
  K.special_parent h hw p ne

theorem specialCentres (a : K.Special z k) (b : K.Special w k) (ne : z ≠ w) : ¬G.adj z w :=
  K.special_centres a b ne

theorem surplus (hz : z ∈ K.kept) (hi : i ∈ K.F z) :
    ((K.B i).filter fun w => G.adj z w).card ≤ K.tau i + 5 * K.C.card + 9 :=
  K.surplus hz hi

theorem total : K.U ≤ (∑ i, K.used i * K.tau i) + (36 * K.C.card + 4) * Fintype.card V :=
  K.total_edges

theorem seats (D : Idx → Finset V) (sub : ∀ i, D i ⊆ K.B i) (h : ∀ i, (D i).card = K.used i) :
    ∃ A : K.Allocation, A.chosen = D :=
  K.fill D sub h

theorem nine (A : K.Allocation) (hz : K.Centre z) :
    (K.group z).card + ∑ i, ((A.chosen i ∩ K.group z).card +
      (K.symbols A i ∩ K.group z).card) ≤ 9 :=
  K.tokens_nine A hz

theorem price :
    K.price r.p z w = (r.p (K.S z).card * (K.F z ∩ K.T w).card +
      r.p (K.S w).card * (K.F w ∩ K.T z).card) / (1 + if (K.S z).card = (K.S w).card then 1 else 0) :=
  Eq.refl (K.price r.p z w)

theorem payment :
    ∑ z ∈ K.kept, ∑ w ∈ K.kept, K.charge r.p z w ≤
      (∑ z ∈ K.kept, K.allowance r.p z) + Fintype.card V * (2022 * (4 * (5 * K.C.card + 9))) :=
  K.payments r.p (fun s _ _ => r.p_max s)

theorem encoding (A : K.Allocation) (hz : K.Centre z) :
    let d := K.shape A z
    2 ≤ d.S.card ∧ d.T ⊆ d.S ∧ (d.S.card = 2 → d.T = ∅) ∧ d.L ⊆ d.S \ d.T ∧
    (∀ k, k ∈ d.L ↔ d.idx k ≠ k) ∧ (∀ j, j ∉ d.S → (d.R j).Nonempty) ∧
    ∀ i, d.extra i ≤ d.contacts i :=
  K.node_valid A hz

theorem omitted (A : K.Allocation) : ((univ \ K.C) \ K.people A).card ≤ 24 * K.C.card :=
  K.absent A

theorem substitution :
    K.delta r.c r.b r.u =
      ∑ z ∈ univ \ K.C, ∑ w ∈ univ \ K.C, K.pair r.c r.full z w :=
  K.delta_eq r

theorem result (sound : ∀ A B : Shape, A.Valid → B.Valid → 0 ≤ A.bill B r + B.bill A r) :
    -(270480 * (K.C.card : ℤ) + 90990) * Fintype.card V ≤ K.delta r.c r.b r.u :=
  K.precise r sound

theorem clique (b : ℕ) :
    G.fives.card ≤ (G.exceptional b).card * Fintype.card V + b * (Fintype.card V)^4 :=
  G.five_count b

theorem join (b : ℕ) :
    G.joins.card ≤ (G.exceptional b).card * (Fintype.card V)^3 + 3 * b * (Fintype.card V)^6 :=
  G.join_count b

theorem good :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ η : ℝ, 0 < η → η < 1 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ H : Critical (Fin n), ∃ b : ℕ, (b : ℝ) ≤ 4 * η * n + 4 ∧
        ((H.exceptional b).card : ℝ) ≤ D * η * (n : ℝ)^4 :=
  typical

theorem density (ε : ℝ) (eps : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ H : Critical (Fin n),
      (H.fives.card : ℝ) ≤ ε * (n : ℝ)^5 ∧ (H.joins.card : ℝ) ≤ ε * (n : ℝ)^7 :=
  corollary_seven ε eps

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
    (r : Row) (sound : r.Sound) :
    let S := fun z => univ.filter fun i => ¬adj z (v i)
    let key := fun z w => 100 * (S z).card + 10 * (S w).card + (S z ∩ S w).card
    (-(270480 * (C.card : ℤ) + 90990) * Fintype.card V ≤
      ∑ z ∈ univ \ C, ∑ w ∈ univ \ C,
        if (S z).card ≤ (S w).card then
          r.c (key z w) - (if adj z w then (r.full (key z w) : ℤ) else 0)
        else 0) :=
  @Erdos917.direct_four V _ adj (@sym) loops bad (@del) v C (@clique) root many (@joint) r sound

end FourAudit

#print axioms Erdos917.Critical.Frame.other
#print axioms Erdos917.Critical.Frame.memS
#print axioms Erdos917.Critical.Frame.sees
#print axioms Erdos917.Critical.Frame.memY
#print axioms Erdos917.Critical.Frame.memT
#print axioms Erdos917.Critical.Frame.touch_sub
#print axioms Erdos917.Critical.Frame.four
#print axioms Erdos917.Critical.Frame.pivotY
#print axioms Erdos917.Critical.Frame.fresh
#print axioms Erdos917.Critical.Frame.proper
#print axioms Erdos917.Critical.Frame.distinct
#print axioms Erdos917.Critical.Frame.palette
#print axioms Erdos917.Critical.Frame.singleton_colour
#print axioms Erdos917.Critical.Frame.witness
#print axioms Erdos917.Critical.Frame.witness_unique
#print axioms Erdos917.Critical.Frame.tip_spec
#print axioms Erdos917.Critical.Frame.avoid_size
#print axioms Erdos917.Critical.Frame.avoid_self
#print axioms Erdos917.Critical.Frame.available
#print axioms Erdos917.Critical.Frame.exists_pivot
#print axioms Erdos917.Critical.Frame.short
#print axioms Erdos917.Critical.Frame.nonzero
#print axioms Erdos917.Critical.Frame.contact_size
#print axioms Erdos917.Critical.Frame.independent
#print axioms Erdos917.Critical.Frame.turn
#print axioms Erdos917.Critical.Frame.turn_pair
#print axioms Erdos917.Critical.Frame.free_pivot
#print axioms Erdos917.Critical.Frame.size_two
#print axioms Erdos917.Critical.Frame.parent_large
#print axioms Erdos917.Critical.Frame.not_singleton
#print axioms Erdos917.Critical.Frame.avoids
#print axioms Erdos917.Critical.Frame.parent_of
#print axioms Erdos917.Critical.Frame.nonempty_parent
#print axioms Erdos917.Critical.Frame.unique_label
#print axioms Erdos917.Critical.Frame.parent_forced
#print axioms Erdos917.Critical.Frame.common_colour
#print axioms Erdos917.Critical.Frame.same_label
#print axioms Erdos917.Critical.Frame.parent_pivot
#print axioms Erdos917.Critical.Frame.picks_spec
#print axioms Erdos917.Critical.Frame.blocked
#print axioms Erdos917.Critical.Frame.second_injection
#print axioms Erdos917.Critical.Frame.picks_unique
#print axioms Erdos917.Critical.Frame.picks_centre
#print axioms Erdos917.Critical.Frame.selected
#print axioms Erdos917.Critical.Frame.owner_eq
#print axioms Erdos917.Critical.Frame.self_owner
#print axioms Erdos917.Critical.Frame.mem_drop
#print axioms Erdos917.Critical.Frame.mem_kept
#print axioms Erdos917.Critical.Frame.dropped_bound
#print axioms Erdos917.Critical.Frame.owner_centre
#print axioms Erdos917.Critical.Frame.centre_kept
#print axioms Erdos917.Critical.Frame.no_touches_at_two
#print axioms Erdos917.Critical.Frame.memL
#print axioms Erdos917.Critical.Frame.father_picks
#print axioms Erdos917.Critical.Frame.father_of
#print axioms Erdos917.Critical.Frame.unused
#print axioms Erdos917.Critical.Frame.slots
#print axioms Erdos917.Critical.Frame.mem_group
#print axioms Erdos917.Critical.Frame.in_group
#print axioms Erdos917.Critical.Frame.self_group
#print axioms Erdos917.Critical.Frame.father_group
#print axioms Erdos917.Critical.Frame.members
#print axioms Erdos917.Critical.Frame.father_inj
#print axioms Erdos917.Critical.Frame.outside_fathers
#print axioms Erdos917.Critical.Frame.group_size
#print axioms Erdos917.Critical.Frame.group_five
#print axioms Erdos917.Critical.Frame.group_contacts
#print axioms Erdos917.Critical.Frame.group_four
#print axioms Erdos917.Critical.Frame.group_nine
#print axioms Erdos917.Critical.Frame.avoid_nine
#print axioms Erdos917.Critical.Frame.safe_one
#print axioms Erdos917.Critical.Frame.safe_other
#print axioms Erdos917.Critical.Frame.simultaneous
#print axioms Erdos917.Critical.Frame.memR
#print axioms Erdos917.Critical.Frame.memF
#print axioms Erdos917.Critical.Frame.parent_rule
#print axioms Erdos917.Critical.Frame.parent_indices
#print axioms Erdos917.Critical.Frame.centre_rule
#print axioms Erdos917.Critical.Frame.forced_missing
#print axioms Erdos917.Critical.Frame.forced_ne
#print axioms Erdos917.Critical.Frame.centre_palette
#print axioms Erdos917.Critical.Frame.nonempty_R
#print axioms Erdos917.Critical.Frame.forced_colour
#print axioms Erdos917.Critical.Frame.common_pivot
#print axioms Erdos917.Critical.Frame.ordinary
#print axioms Erdos917.Critical.Frame.particular
#print axioms Erdos917.Critical.Frame.special_parent
#print axioms Erdos917.Critical.Frame.special_centres
#print axioms Erdos917.Critical.Frame.forbidden_nonedge
#print axioms Erdos917.Critical.Frame.memB
#print axioms Erdos917.Critical.Frame.mem_links
#print axioms Erdos917.Critical.Frame.mem_side
#print axioms Erdos917.Critical.Frame.memNB
#print axioms Erdos917.Critical.Frame.first_witness
#print axioms Erdos917.Critical.Frame.first_injection
#print axioms Erdos917.Critical.Frame.first_kept
#print axioms Erdos917.Critical.Frame.first_budget
#print axioms Erdos917.Critical.Frame.solo_count
#print axioms Erdos917.Critical.Frame.lost
#print axioms Erdos917.Critical.Frame.surplus
#print axioms Erdos917.Critical.Frame.sum_mark
#print axioms Erdos917.Critical.Frame.rich_count
#print axioms Erdos917.Critical.Frame.used_mul
#print axioms Erdos917.Critical.Frame.cover
#print axioms Erdos917.Critical.Frame.edges
#print axioms Erdos917.Critical.Frame.total_edges
#print axioms Erdos917.Critical.Frame.fill
#print axioms Erdos917.Critical.Frame.allocate
#print axioms Erdos917.Critical.Frame.mem_contacts
#print axioms Erdos917.Critical.Frame.contact_sum
#print axioms Erdos917.Critical.Frame.mem_centres
#print axioms Erdos917.Critical.Frame.regroup
#print axioms Erdos917.Critical.Frame.assigned_sub
#print axioms Erdos917.Critical.Frame.assigned_size
#print axioms Erdos917.Critical.Frame.no_repeat
#print axioms Erdos917.Critical.Frame.symbol_count
#print axioms Erdos917.Critical.Frame.omitY_bound
#print axioms Erdos917.Critical.Frame.completion
#print axioms Erdos917.Critical.Frame.tokens_nine
#print axioms Erdos917.Critical.Frame.symbol_total
#print axioms Erdos917.Critical.Frame.assigned_total
#print axioms Erdos917.Critical.Frame.flip_cross
#print axioms Erdos917.Critical.Frame.unit_bound
#print axioms Erdos917.Critical.Frame.sum_units
#print axioms Erdos917.Critical.Frame.price_symm
#print axioms Erdos917.Critical.Frame.orientations
#print axioms Erdos917.Critical.Frame.symmetrize
#print axioms Erdos917.Critical.Frame.direct_bound
#print axioms Erdos917.Critical.Frame.payments
#print axioms Erdos917.Critical.Frame.adjacent_price
#print axioms Erdos917.Critical.Frame.edge_budget
#print axioms Erdos917.Critical.Row.u_max
#print axioms Erdos917.Critical.Row.p_max
#print axioms Erdos917.Critical.Row.b_max
#print axioms Erdos917.Critical.Row.b_low
#print axioms Erdos917.Critical.Row.c_limits
#print axioms Erdos917.Critical.Row.full_max
#print axioms Erdos917.Critical.Frame.pair_limits
#print axioms Erdos917.Critical.Frame.in_side
#print axioms Erdos917.Critical.Frame.key_iff
#print axioms Erdos917.Critical.Frame.edge_indicator
#print axioms Erdos917.Critical.Frame.edge_i
#print axioms Erdos917.Critical.Frame.edge_U
#print axioms Erdos917.Critical.Frame.replace_u
#print axioms Erdos917.Critical.Frame.delta_eq
#print axioms Erdos917.Critical.Frame.node_label
#print axioms Erdos917.Critical.Frame.sum_nodes
#print axioms Erdos917.Critical.Frame.node_mask
#print axioms Erdos917.Critical.Frame.node_hit
#print axioms Erdos917.Critical.Frame.node_parent
#print axioms Erdos917.Critical.Frame.node_centre
#print axioms Erdos917.Critical.Frame.node_forces
#print axioms Erdos917.Critical.Frame.node_F
#print axioms Erdos917.Critical.Frame.node_special
#print axioms Erdos917.Critical.Frame.node_forbidden
#print axioms Erdos917.Critical.Frame.node_contacts
#print axioms Erdos917.Critical.Frame.node_singles
#print axioms Erdos917.Critical.Frame.node_valid
#print axioms Erdos917.Critical.Frame.node_price
#print axioms Erdos917.Critical.Frame.node_residual
#print axioms Erdos917.Critical.Frame.people_outside
#print axioms Erdos917.Critical.Frame.absent
#print axioms Erdos917.Critical.Frame.kept_people
#print axioms Erdos917.Critical.Frame.as_single
#print axioms Erdos917.Critical.Frame.separate
#print axioms Erdos917.Critical.Frame.separate_classes
#print axioms Erdos917.Critical.Frame.sum_kept
#print axioms Erdos917.Critical.Frame.actual_total
#print axioms Erdos917.Critical.Frame.actual_sum
#print axioms Erdos917.Critical.Frame.base_total
#print axioms Erdos917.Critical.Frame.residual_total
#print axioms Erdos917.Critical.Frame.single_total
#print axioms Erdos917.Critical.Frame.extra_total
#print axioms Erdos917.Critical.Frame.u_total
#print axioms Erdos917.Critical.Frame.p_total
#print axioms Erdos917.Critical.Frame.sum_bills
#print axioms Erdos917.Critical.Frame.base_budget
#print axioms Erdos917.Critical.Frame.whole_pair
#print axioms Erdos917.Critical.Frame.no_single_fee
#print axioms Erdos917.Critical.Frame.internal
#print axioms Erdos917.Critical.Frame.graph_fees
#print axioms Erdos917.Critical.Frame.fees_kept
#print axioms Erdos917.Critical.Frame.pair_kept
#print axioms Erdos917.Critical.Frame.u_cost
#print axioms Erdos917.Critical.Frame.net
#print axioms Erdos917.Critical.Frame.low_pair
#print axioms Erdos917.Critical.Frame.rectangle
#print axioms Erdos917.Critical.Frame.restore
#print axioms Erdos917.Critical.Frame.precise
#print axioms Erdos917.Critical.Frame.score
#print axioms Erdos917.Critical.Frame.score_full
#print axioms Erdos917.direct_four
#print axioms Erdos917.Critical.mem_exceptional
#print axioms Erdos917.Critical.mem_fives
#print axioms Erdos917.Critical.mem_joins
#print axioms Erdos917.Critical.ban_five
#print axioms Erdos917.Critical.one_mask
#print axioms Erdos917.Critical.ban_join
#print axioms Erdos917.Critical.anchored_count
#print axioms Erdos917.Critical.five_count
#print axioms Erdos917.Critical.join_count
#print axioms Erdos917.Critical.sparse
#print axioms Erdos917.Critical.Packing.left_end
#print axioms Erdos917.Critical.Packing.right_end
#print axioms Erdos917.Critical.Packing.extend
#print axioms Erdos917.Critical.Packing.maximum
#print axioms Erdos917.Critical.Packing.packed
#print axioms Erdos917.Critical.Packing.alternate
#print axioms Erdos917.Critical.Packing.ends_total
#print axioms Erdos917.Critical.Packing.edge_disjoint
#print axioms Erdos917.Critical.Packing.prescribed
#print axioms Erdos917.Critical.Packing.quadratic
#print axioms Erdos917.Critical.Packing.few_packed
#print axioms Erdos917.Critical.Packing.few_heavy
#print axioms Erdos917.Critical.Packing.positions
#print axioms Erdos917.Critical.Packing.different
#print axioms Erdos917.Critical.Packing.face_root
#print axioms Erdos917.Critical.Packing.face_adj
#print axioms Erdos917.Critical.Packing.root_ext
#print axioms Erdos917.Critical.Packing.slices
#print axioms Erdos917.Critical.Packing.crowded_bound
#print axioms Erdos917.Critical.Packing.low_bound
#print axioms Erdos917.Critical.Packing.banned_bound
#print axioms Erdos917.Critical.Packing.cover_size
#print axioms Erdos917.Critical.Packing.many
#print axioms Erdos917.Critical.Packing.joint
#print axioms Erdos917.Critical.Packing.exceptional_subset
#print axioms Erdos917.Critical.typical
#print axioms Erdos917.Critical.corollary_seven
#print axioms Erdos917.Critical.local_uniform
#print axioms FourAudit.roots
#print axioms FourAudit.common
#print axioms FourAudit.colours
#print axioms FourAudit.untouched
#print axioms FourAudit.first
#print axioms FourAudit.distinct
#print axioms FourAudit.independence
#print axioms FourAudit.chosen
#print axioms FourAudit.second
#print axioms FourAudit.centre
#print axioms FourAudit.dropped
#print axioms FourAudit.budget
#print axioms FourAudit.both
#print axioms FourAudit.available
#print axioms FourAudit.forced
#print axioms FourAudit.clash
#print axioms FourAudit.ownDeletion
#print axioms FourAudit.specialParent
#print axioms FourAudit.specialCentres
#print axioms FourAudit.surplus
#print axioms FourAudit.total
#print axioms FourAudit.seats
#print axioms FourAudit.nine
#print axioms FourAudit.price
#print axioms FourAudit.payment
#print axioms FourAudit.encoding
#print axioms FourAudit.omitted
#print axioms FourAudit.substitution
#print axioms FourAudit.result
#print axioms FourAudit.clique
#print axioms FourAudit.join
#print axioms FourAudit.good
#print axioms FourAudit.density
#print axioms FourAudit.raw

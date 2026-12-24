module

public import FourEncoding

/-! Aggregate the finite pair signs, retaining actual singleton multiplicities. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical.Frame

variable {V : Type} [Fintype V] {G : Critical V} (K : Frame G)
variable {x y z w : V} {i j k l : Idx}
variable (A : K.Allocation)

@[expose] def people : Finset V := K.kept ∪ univ.biUnion (K.assigned A)

theorem people_outside : K.people A ⊆ univ \ K.C := by
  intro x hx
  refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
  rcases mem_union.mp hx with a|b
  · exact (K.mem_kept.mp a).1.1
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp b
  exact (K.memY.mp (K.assigned_sub A i hi)).1

theorem absent :
    ((univ \ K.C) \ K.people A).card ≤ 24 * K.C.card := by
  have sub : (univ \ K.C) \ K.people A ⊆ K.dropped ∪ K.omitY A := by
    intro x hx
    obtain ⟨a,no⟩ := mem_sdiff.mp hx
    have out := (mem_sdiff.mp a).2
    rw [mem_union]
    by_cases large : 2 ≤ (K.S x).card
    · left
      by_contra nd
      exact no (mem_union.mpr (.inl (K.mem_kept.mpr ⟨⟨out,large⟩,nd⟩)))
    have := K.nonzero out
    obtain ⟨i,h⟩ := card_eq_one.mp (show (K.S x).card = 1 by omega)
    right
    refine mem_biUnion.mpr ⟨i,mem_univ _,mem_sdiff.mpr ⟨K.memY.mpr ⟨out,h⟩,?_⟩⟩
    exact fun hi => no (mem_union.mpr (.inr (mem_biUnion.mpr ⟨i,mem_univ _,hi⟩)))
  have a := (card_le_card sub).trans (card_union_le _ _)
  have b := K.dropped_bound
  have c := K.omitY_bound A
  omega

theorem kept_people : K.kept ⊆ K.people A := subset_union_left

theorem as_single (hx : x ∈ K.people A) (nd : x ∉ K.kept) : (K.S x).card = 1 := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp ((mem_union.mp hx).resolve_left nd)
  exact card_eq_one.mpr ⟨i,(K.memY.mp (K.assigned_sub A i hi)).2⟩

theorem separate : Disjoint K.kept (univ.biUnion (K.assigned A)) := by
  rw [disjoint_left]
  intro x hx hy
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hy
  exact K.not_singleton (K.mem_kept.mp hx).1 i (K.assigned_sub A i hi)

theorem separate_classes : (↑(univ : Finset Idx) : Set Idx).PairwiseDisjoint (K.assigned A) := by
  intro i _ j _ ne
  rw [Function.onFun,disjoint_left]
  intro x hi hj
  have a := (K.memY.mp (K.assigned_sub A i hi)).2
  have b := (K.memY.mp (K.assigned_sub A j hj)).2
  exact ne (singleton_inj.mp (a.symm.trans b))

theorem sum_kept {M : Type} [AddCommMonoid M] (f : V → M) :
    ∑ z ∈ K.centres, ∑ x ∈ K.group z, f x = ∑ x ∈ K.kept, f x := by
  have inter (z : V) : K.kept ∩ K.group z = K.group z :=
    inter_eq_right.mpr (filter_subset _ _)
  simpa only [inter] using K.regroup K.kept (fun _ hx => hx) f

theorem actual_total (f : Finset Idx → ℤ) :
    ∑ z ∈ K.centres, (K.shape A z).actual f = ∑ x ∈ K.people A, f (K.S x) := by
  have one (z : V) (hz : z ∈ K.centres) :
      ∑ a ∈ (K.shape A z).nodes, f ((K.shape A z).mask a) =
      ∑ x ∈ K.group z, f (K.S x) := by
    rw [← K.sum_nodes A (K.mem_centres.mp hz) (fun x => f (K.S x))]
    exact sum_congr rfl fun _ ha => by rw [K.node_mask A ha]
  have two (i : Idx) :
      ∑ z ∈ K.centres, ((K.shape A z).singles i : ℤ) * f {i} =
      ∑ x ∈ K.assigned A i, f (K.S x) := by
    have cnt : ∑ z ∈ K.centres, (K.shape A z).singles i = K.used i :=
      (sum_congr rfl fun _ hz => K.node_singles A (K.mem_centres.mp hz) i).trans (K.assigned_total A i)
    rw [← sum_mul,← Nat.cast_sum,cnt,← K.assigned_size A]
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro x hx
    rw [(K.memY.mp (K.assigned_sub A i hx)).2]
  unfold Shape.actual people
  rw [sum_union (K.separate A),sum_biUnion (K.separate_classes A),sum_add_distrib]
  congr 1
  · exact (sum_congr rfl one).trans (K.sum_kept (fun x => f (K.S x)))
  · rw [sum_comm]
    exact sum_congr rfl fun i _ => two i


omit [Fintype V] in
theorem actual_sum (s : Finset V) (D : Shape) (f : V → Finset Idx → ℤ) :
    ∑ w ∈ s, D.actual (f w) = D.actual (fun m => ∑ w ∈ s, f w m) := by
  unfold Shape.actual
  rw [sum_add_distrib]
  congr 1
  · exact sum_comm
  · rw [sum_comm]
    simp only [mul_sum]

variable (r : Row)

theorem base_total :
    ∑ z ∈ K.centres, ∑ w ∈ K.centres,
      (K.shape A z).actual (fun s => (K.shape A w).actual (Shape.base r s)) =
    ∑ x ∈ K.people A, ∑ y ∈ K.people A, Shape.base r (K.S x) (K.S y) := by
  rw [← K.actual_total A (fun s => ∑ y ∈ K.people A, Shape.base r s (K.S y))]
  apply sum_congr rfl
  intro z _
  rw [actual_sum _ _ (fun w s => (K.shape A w).actual (Shape.base r s))]
  simp_rw [K.actual_total A]

theorem residual_total :
    ∑ z ∈ K.centres, ∑ w ∈ K.centres,
      ∑ a ∈ (K.shape A z).nodes, ∑ b ∈ (K.shape A w).nodes,
        (K.shape A z).residual (K.shape A w) r a b =
    ∑ x ∈ K.kept, ∑ y ∈ K.kept, K.rawResidual r x y := by
  have row (z w : V) (hz : z ∈ K.centres) (hw : w ∈ K.centres) :
      ∑ a ∈ (K.shape A z).nodes, ∑ b ∈ (K.shape A w).nodes,
        (K.shape A z).residual (K.shape A w) r a b =
      ∑ x ∈ K.group z, ∑ y ∈ K.group w, K.rawResidual r x y := by
    rw [← K.sum_nodes A (K.mem_centres.mp hz) (fun x => ∑ y ∈ K.group w, K.rawResidual r x y)]
    apply sum_congr rfl
    intro a ha
    rw [← K.sum_nodes A (K.mem_centres.mp hw) (K.rawResidual r (K.node z a))]
    exact sum_congr rfl fun _ hb =>
      K.node_residual A r (K.mem_centres.mp hz) (K.mem_centres.mp hw) ha hb
  rw [← K.sum_kept (fun x => ∑ y ∈ K.kept, K.rawResidual r x y)]
  apply sum_congr rfl
  intro z hz
  refine Eq.trans (sum_congr rfl fun w hw => row z w hz hw) ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => K.sum_kept (K.rawResidual r x)

theorem single_total (i : Idx) : ∑ z ∈ K.centres, (K.shape A z).singles i = K.used i :=
  (sum_congr rfl fun _ hz => K.node_singles A (K.mem_centres.mp hz) i).trans (K.assigned_total A i)

theorem extra_total (i : Idx) : ∑ z ∈ K.centres, (K.shape A z).extra i = K.tau i :=
  K.symbol_total A i

theorem u_total :
    ∑ z ∈ K.centres, ∑ w ∈ K.centres, ∑ i,
      r.u * (K.shape A z).singles i * (K.shape A w).extra i =
      r.u * ∑ i, K.used i * K.tau i := by
  have row (z : V) :
      ∑ w ∈ K.centres, ∑ i, r.u * (K.shape A z).singles i * (K.shape A w).extra i =
      ∑ i, r.u * (K.shape A z).singles i * K.tau i := by
    rw [sum_comm]
    simp_rw [← mul_sum,K.extra_total A]
  simp_rw [row]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [← sum_mul,← mul_sum,K.single_total A,mul_assoc]

theorem p_total :
    ∑ z ∈ K.centres, ∑ w ∈ K.centres, ∑ a ∈ (K.shape A z).nodes,
      r.p ((K.shape A z).mask a).card * ∑ i ∈ (K.shape A z).F a, (K.shape A w).extra i =
      ∑ x ∈ K.kept, K.allowance r.p x := by
  rw [← K.sum_kept (K.allowance r.p)]
  apply sum_congr rfl
  intro z hz
  have c := K.mem_centres.mp hz
  rw [← K.sum_nodes A c (K.allowance r.p),sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [K.node_mask A ha,K.node_F A c ha,← mul_sum,allowance,sum_comm]
  simp_rw [K.extra_total A]


/-- The diagonal of the shape sum uses a second copy of the same type.
Actual within-group edges will be charged separately. -/
theorem sum_bills (sound : r.Sound) :
    0 ≤ ∑ z ∈ K.centres, ∑ w ∈ K.centres, (K.shape A z).bill (K.shape A w) r := by
  let f := fun z w => (K.shape A z).bill (K.shape A w) r
  have good : 0 ≤ ∑ z ∈ K.centres, ∑ w ∈ K.centres, (f z w + f w z) :=
    sum_nonneg fun z hz => sum_nonneg fun w hw =>
      sound _ _ (K.node_valid A (K.mem_centres.mp hz)) (K.node_valid A (K.mem_centres.mp hw))
  have switch : ∑ z ∈ K.centres, ∑ w ∈ K.centres, f w z =
      ∑ z ∈ K.centres, ∑ w ∈ K.centres, f z w := sum_comm
  simp only [sum_add_distrib] at good
  rw [switch] at good
  change 0 ≤ ∑ z ∈ K.centres, ∑ w ∈ K.centres, f z w
  omega

theorem base_budget (sound : r.Sound) :
    ((∑ x ∈ K.kept, ∑ y ∈ K.kept, K.rawResidual r x y : ℕ) : ℤ)
    + ((r.u * ∑ i, K.used i * K.tau i : ℕ) : ℤ)
    + ((∑ x ∈ K.kept, K.allowance r.p x : ℕ) : ℤ) ≤
    ∑ x ∈ K.people A, ∑ y ∈ K.people A, Shape.base r (K.S x) (K.S y) := by
  have h := K.sum_bills A r sound
  simp only [Shape.bill,sum_sub_distrib,← Nat.cast_sum] at h
  rw [K.base_total A r,K.residual_total A r,K.u_total A r,K.p_total A r] at h
  omega

end Erdos917.Critical.Frame

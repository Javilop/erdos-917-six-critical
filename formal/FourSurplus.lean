module

public import FourForce

/-! The first injection, exact finite errors for U and (8), and their original domains. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical.Frame

variable {V : Type} [Fintype V] {G : Critical V} (K : Frame G)
variable {x y z w : V} {i j k l : Idx}

/-- `X_i` with `Y_i` and `C` removed, before dropping any parents. -/
@[expose] def side (i : Idx) : Finset V :=
  univ.filter fun z => z ∉ K.C ∧ i ∈ K.S z ∧ z ∉ K.Y i

@[expose] def links (i : Idx) (z : V) : Finset V := (K.Y i).filter fun x => G.adj z x
@[expose] def e (i : Idx) : ℕ := ∑ z ∈ K.side i, (K.links i z).card
@[expose] def U : ℕ := ∑ i, K.e i

@[expose] def B (i : Idx) : Finset V := K.kept.filter fun z => i ∈ K.T z
@[expose] def solo (i : Idx) : Finset V := (K.B i).filter fun z => (K.links i z).card = 1
@[expose] def NB (z : V) (i : Idx) : Finset V := (K.B i).filter fun w => G.adj z w
@[expose] def used (i : Idx) : ℕ := min (K.Y i).card (K.B i).card
@[expose] def tau (i : Idx) : ℕ := (K.B i).card - K.used i

theorem memB : z ∈ K.B i ↔ z ∈ K.kept ∧ i ∈ K.T z := mem_filter
theorem mem_links : x ∈ K.links i z ↔ x ∈ K.Y i ∧ G.adj z x := mem_filter
theorem mem_side : z ∈ K.side i ↔ z ∉ K.C ∧ i ∈ K.S z ∧ z ∉ K.Y i := by simp [side]
theorem memNB : w ∈ K.NB z i ↔ w ∈ K.B i ∧ G.adj z w := mem_filter

theorem first_witness (hx : x ∈ K.Y i) (ne : i ≠ j) :
    i ∈ K.T (K.spot x j i) ∧ K.links i (K.spot x j i) = {x} := by
  have piv := K.pivotY hx ne
  have miss : i ∈ K.S x := by simp [(K.memY.mp hx).2]
  obtain ⟨e,_,_,hi⟩ := K.witness piv miss
  refine ⟨K.memT.mpr ⟨hi,x,hx,G.symm e⟩,?_⟩
  ext y
  rw [mem_singleton,K.mem_links]
  exact ⟨fun h => K.witness_unique piv miss h.1 h.2,fun eq => eq.symm ▸ ⟨hx,G.symm e⟩⟩

theorem first_injection (ne : i ≠ j) :
    Set.InjOn (fun x => K.spot x j i) ↑(K.Y i) := by
  intro x hx y hy eq
  have a := (K.first_witness hx ne).2
  change K.spot x j i = K.spot y j i at eq
  rw [eq,(K.first_witness hy ne).2] at a
  exact (singleton_inj.mp a).symm

theorem first_kept (hx : x ∈ K.Y i) (ne : i ≠ j) (out : K.spot x j i ∉ K.C)
    (keep : K.spot x j i ∉ K.dropped) : K.spot x j i ∈ K.solo i := by
  obtain ⟨hit,eq⟩ := K.first_witness hx ne
  have h := K.mem_kept.mpr ⟨⟨out,K.contact_size out hit⟩,keep⟩
  exact mem_filter.mpr ⟨K.memB.mpr ⟨h,hit⟩,by simp [eq]⟩

/-- At a prescribed pivot, pay for omitted witnesses once and subtract
only the explicitly excluded endpoints from the injection's domain. -/
theorem first_budget (ne : i ≠ j) (A D : Finset V)
    (h : ∀ x ∈ K.Y i, x ∉ A → K.spot x j i ∈ K.solo i → K.spot x j i ∈ D) :
    (K.Y i).card ≤ D.card + 5 * K.C.card + A.card := by
  have bound : (K.Y i \ A).card ≤ (D ∪ K.C ∪ K.dropped).card := by
    apply card_le_card_of_injOn (fun x => K.spot x j i)
    · intro x hx
      obtain ⟨hy,safe⟩ := mem_sdiff.mp hx
      rw [mem_coe,mem_union,mem_union]
      by_cases nd : K.spot x j i ∈ K.dropped
      · exact .inr nd
      by_cases out : K.spot x j i ∈ K.C
      · exact .inl (.inr out)
      exact .inl (.inl (h x hy safe (K.first_kept hy ne out nd)))
    · intro x hx y hy eq
      exact K.first_injection ne (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 eq
  have a := card_union_le D K.C
  have b := card_union_le (D ∪ K.C) K.dropped
  have c := K.dropped_bound
  have d := card_le_card_sdiff_add_card (s := K.Y i) (t := A)
  omega

theorem solo_count (i : Idx) : (K.Y i).card ≤ (K.solo i).card + 5 * K.C.card := by
  obtain ⟨j,h,_,_⟩ := free_pivot i i i
  simpa using K.first_budget h.symm ∅ (K.solo i) (fun _ _ _ a => a)

theorem lost (i : Idx) : (K.Y i).card - K.used i ≤ 5 * K.C.card := by
  have b := K.solo_count i
  have c : (K.solo i).card ≤ (K.B i).card := card_le_card (filter_subset _ _)
  unfold used
  omega

/-- Equation (8), with a finite constant uniform in the vertex and index. -/
theorem surplus (hz : z ∈ K.kept) (hi : i ∈ K.F z) :
    (K.NB z i).card ≤ K.tau i + 5 * K.C.card + 9 := by
  obtain ⟨j,hj⟩ := K.memF.mp hi
  have ne := K.forced_ne hj
  have bound := K.first_budget ne (K.avoid (K.owner z)) (K.B i \ K.NB z i) (by
    intro x hx safe hs
    have piv := K.pivotY hx ne
    have miss : i ∈ K.S x := by simp [(K.memY.mp hx).2]
    have w := K.witness piv miss
    have col := K.forced_colour hz hj piv safe
    have hw : K.spot x j i ∈ K.B i := (mem_filter.mp hs).1
    have out := (K.mem_kept.mp (K.memB.mp hw).1).1.1
    have no := K.common_colour piv (K.mem_kept.mp hz).1.1 out (col.trans w.2.1.symm)
    exact mem_sdiff.mpr ⟨hw,fun h => no (K.memNB.mp h).2⟩)
  have size := K.avoid_nine (K.owner_centre hz)
  have eq := card_sdiff_add_card_eq_card (show K.NB z i ⊆ K.B i from filter_subset _ _)
  unfold tau used
  omega


theorem sum_mark (s : Finset V) (b : ℕ) :
    ∑ x : V, (if x ∈ s then b else 0) = s.card * b := by
  rw [← sum_filter]
  simp

theorem rich_count (i : Idx) : (K.B i \ K.solo i).card ≤ K.tau i + 5 * K.C.card := by
  have b := K.solo_count i
  have c := card_sdiff_add_card_eq_card (show K.solo i ⊆ K.B i from filter_subset _ _)
  unfold tau used
  omega

theorem used_mul (i : Idx) : K.tau i * (K.Y i).card = K.used i * K.tau i := by
  unfold tau used
  rcases Nat.le_total (K.Y i).card (K.B i).card with h|h
  · rw [Nat.min_eq_left h,mul_comm]
  · simp [Nat.min_eq_right h]

/-- Every edge on the original domain is covered. Dropped parents cost at
most `n` each. All contacts with exactly one neighbour together cost `n`. -/
theorem cover (i : Idx) :
    K.e i ≤ (K.B i \ K.solo i).card * (K.Y i).card +
      K.dropped.card * Fintype.card V + Fintype.card V := by
  let R := K.B i \ K.solo i
  let price := fun z => (if z ∈ R then (K.Y i).card else 0) +
    (if z ∈ K.dropped then Fintype.card V else 0) + 1
  have point : ∀ z ∈ K.side i, (K.links i z).card ≤ price z := by
    intro z hz
    obtain ⟨out,miss,_⟩ := K.mem_side.mp hz
    have cap : (K.links i z).card ≤ (K.Y i).card := card_le_card (filter_subset _ _)
    have cap' := cap.trans (card_le_univ _)
    unfold price
    by_cases nd : z ∈ K.dropped
    · rw [ite_eq_left nd]
      omega
    by_cases rich : z ∈ R
    · rw [ite_eq_left rich]
      omega
    have small : (K.links i z).card ≤ 1 := by
      by_contra! h
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (K.links i z).card by omega)
      have hit : i ∈ K.T z := K.memT.mpr ⟨miss,x,K.mem_links.mp hx⟩
      have keep := K.mem_kept.mpr ⟨⟨out,K.contact_size out hit⟩,nd⟩
      have b := K.memB.mpr ⟨keep,hit⟩
      exact rich (mem_sdiff.mpr ⟨b,fun s => (ne_of_gt h) (mem_filter.mp s).2⟩)
    omega
  calc
    _ ≤ ∑ z ∈ K.side i, price z := sum_le_sum point
    _ ≤ ∑ z, price z := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ = _ := by
      unfold price R
      rw [sum_add_distrib,sum_add_distrib,sum_mark,sum_mark]
      simp

theorem edges (i : Idx) :
    K.e i ≤ K.used i * K.tau i + (9 * K.C.card + 1) * Fintype.card V := by
  have b := Nat.mul_le_mul_right (K.Y i).card (K.rich_count i)
  rw [add_mul,K.used_mul] at b
  have c := Nat.mul_le_mul_left (5 * K.C.card) (card_le_univ (K.Y i))
  have d := Nat.mul_le_mul_right (Fintype.card V) K.dropped_bound
  have e := K.cover i
  rw [add_mul,one_mul,mul_assoc]
  simp only [mul_assoc] at c d b
  omega

/-- The `U` on the left still counts the vertices whose chosen witness
landed in `C`. No restriction to the retained vertices is implicit. -/
theorem total_edges :
    K.U ≤ (∑ i, K.used i * K.tau i) + (36 * K.C.card + 4) * Fintype.card V := by
  have b := sum_le_sum (s := (univ : Finset Idx)) fun i _ => K.edges i
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at b
  have four' : Fintype.card Idx = 4 := by simp [Idx]
  rw [four'] at b
  unfold U
  convert b using 1
  ring

end Erdos917.Critical.Frame

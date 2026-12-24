module

public import FourSurplus

/-! Assign singleton vertices to contacts and count the remaining formal symbols. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical.Frame

variable {V : Type} [Fintype V] {G : Critical V} (K : Frame G)
variable {x y z w : V} {i j k l : Idx}

/-- `chosen i` is a set of touching vertices (slots), not a subset of `Y i`.
The seat function places an actual member of `Y i` at each such slot. -/
structure Allocation where
  chosen : Idx → Finset V
  seat : Idx → V → V
  sub : ∀ i, chosen i ⊆ K.B i
  size : ∀ i, (chosen i).card = K.used i
  place : ∀ i x, x ∈ chosen i → seat i x ∈ K.Y i
  inj : ∀ i, Set.InjOn (seat i) ↑(chosen i)

/-- The slots in each class can be selected arbitrarily. No condition on
the edges between a slot and its assigned singleton is imposed. -/
theorem fill (D : Idx → Finset V) (sub : ∀ i, D i ⊆ K.B i) (size : ∀ i, (D i).card = K.used i) :
    ∃ A : K.Allocation, A.chosen = D := by
  have enough (i : Idx) : Fintype.card ↥(D i) ≤ Fintype.card ↥(K.Y i) := by
    rw [Fintype.card_coe,Fintype.card_coe,size]
    exact min_le_left _ _
  let f (i : Idx) := (Function.Embedding.nonempty_of_card_le (enough i)).some
  let g (i : Idx) (x : V) := if hx : x ∈ D i then (f i ⟨x,hx⟩).val else x
  refine ⟨⟨D,g,sub,size,?_,?_⟩,rfl⟩
  · intro i x hx
    unfold g
    rw [dite_eq_left hx]
    exact (f i ⟨x,hx⟩).property
  · intro i x hx y hy eq
    change x ∈ D i at hx
    change y ∈ D i at hy
    unfold g at eq
    rw [dite_eq_left hx,dite_eq_left hy] at eq
    exact congrArg Subtype.val ((f i).injective (Subtype.ext eq))

theorem allocate : Nonempty K.Allocation := by
  have ex (i : Idx) : ∃ t ⊆ K.B i, t.card = K.used i :=
    le_card_iff_exists_subset_card.mp (min_le_right _ _)
  obtain ⟨A,_⟩ := K.fill (fun i => (ex i).choose)
    (fun i => (ex i).choose_spec.1) (fun i => (ex i).choose_spec.2)
  exact ⟨A⟩

@[expose] def contacts (z : V) (i : Idx) : Finset V := K.B i ∩ K.group z

theorem mem_contacts : x ∈ K.contacts z i ↔ x ∈ K.group z ∧ i ∈ K.T x := by
  rw [contacts,mem_inter,K.memB]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(K.mem_group.mp h.1).1,h.2⟩,h.1⟩⟩

theorem contact_sum (z : V) :
    ∑ i, (K.contacts z i).card = ∑ y ∈ K.group z, (K.T y).card := by
  have row (i : Idx) : K.contacts z i = (K.group z).filter fun y => i ∈ K.T y := by
    ext y
    rw [K.mem_contacts,mem_filter]
  calc
    _ = ∑ i, ∑ y ∈ K.group z, (if i ∈ K.T y then 1 else 0) := by
      apply sum_congr rfl
      intro i _
      rw [row,sum_boole,Nat.cast_id]
    _ = _ := by rw [sum_comm]; simp

/-- All surviving vertices belong to one and only one centre. -/
@[expose] def centres : Finset V := univ.filter K.Centre

theorem mem_centres : z ∈ K.centres ↔ K.Centre z := by simp [centres]

theorem regroup {M : Type} [AddCommMonoid M] (b : Finset V) (hb : b ⊆ K.kept) (f : V → M) :
    ∑ z ∈ K.centres, ∑ y ∈ b ∩ K.group z, f y = ∑ y ∈ b, f y := by
  have row (z : V) : b ∩ K.group z = b.filter fun y => K.owner y = z := by
    ext y
    rw [mem_inter,K.mem_group,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hb h.1,h.2⟩⟩
  simp_rw [row]
  refine Eq.trans (sum_subset (subset_univ K.centres) ?_) (sum_fiberwise b K.owner f)
  intro z _ h
  apply sum_eq_zero
  intro y hy
  obtain ⟨a,rfl⟩ := mem_filter.mp hy
  exact (h (K.mem_centres.mpr (K.owner_centre (hb a)))).elim

variable (A : K.Allocation)

@[expose] def assigned (i : Idx) : Finset V := (A.chosen i).image (A.seat i)
@[expose] def symbols (i : Idx) : Finset V := K.B i \ A.chosen i
@[expose] def omitY : Finset V := univ.biUnion fun i => K.Y i \ K.assigned A i

theorem assigned_sub (i : Idx) : K.assigned A i ⊆ K.Y i := by
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact A.place i x hx

theorem assigned_size (i : Idx) : (K.assigned A i).card = K.used i :=
  (card_image_of_injOn (A.inj i)).trans (A.size i)

theorem no_repeat (hx : x ∈ A.chosen i) (hy : y ∈ A.chosen j)
    (eq : A.seat i x = A.seat j y) : i = j ∧ x = y := by
  have a := (K.memY.mp (A.place i x hx)).2
  have b := (K.memY.mp (A.place j y hy)).2
  rw [eq,b] at a
  have same := (singleton_inj.mp a).symm
  subst j
  exact ⟨rfl,A.inj i hx hy eq⟩

theorem symbol_count (i : Idx) : (K.symbols A i).card = K.tau i := by
  rw [symbols,card_sdiff_of_subset (A.sub i),A.size,tau]

theorem omitY_bound : (K.omitY A).card ≤ 20 * K.C.card := by
  calc
    _ ≤ ∑ i, (K.Y i \ K.assigned A i).card := card_biUnion_le
    _ ≤ ∑ _ : Idx, 5 * K.C.card := by
      apply sum_le_sum
      intro i _
      rw [card_sdiff_of_subset (K.assigned_sub A i),K.assigned_size A]
      exact K.lost i
    _ = _ := by simp [Idx]; ring

/-- At each index the group has exactly its original number of contact
slots. The unused slots are distinguishable copies of the same symbol. -/
theorem completion (z : V) (i : Idx) :
    (A.chosen i ∩ K.group z).card + (K.symbols A i ∩ K.group z).card =
      (K.contacts z i).card := by
  have sub : A.chosen i ∩ K.group z ⊆ K.contacts z i :=
    fun _ h => mem_inter.mpr ⟨A.sub i (mem_inter.mp h).1,(mem_inter.mp h).2⟩
  have eq : K.symbols A i ∩ K.group z = K.contacts z i \ (A.chosen i ∩ K.group z) := by
    ext x
    simp [symbols,contacts]
    tauto
  rw [eq,add_comm,card_sdiff_add_card_eq_card sub]

theorem tokens_nine (hz : K.Centre z) :
    (K.group z).card + ∑ i, ((A.chosen i ∩ K.group z).card +
      (K.symbols A i ∩ K.group z).card) ≤ 9 := by
  simp_rw [K.completion A]
  rw [K.contact_sum]
  exact K.group_nine hz

theorem symbol_total (i : Idx) :
    ∑ z ∈ K.centres, (K.symbols A i ∩ K.group z).card = K.tau i := by
  have sub : K.symbols A i ⊆ K.kept :=
    fun _ h => (K.memB.mp (mem_sdiff.mp h).1).1
  simpa [K.symbol_count A] using K.regroup _ sub (fun _ => 1 : V → ℕ)

theorem assigned_total (i : Idx) :
    ∑ z ∈ K.centres, (A.chosen i ∩ K.group z).card = K.used i := by
  have sub : A.chosen i ⊆ K.kept := fun _ h => (K.memB.mp (A.sub i h)).1
  simpa [A.size] using K.regroup _ sub (fun _ => 1 : V → ℕ)

end Erdos917.Critical.Frame

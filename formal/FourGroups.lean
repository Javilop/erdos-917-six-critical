module

public import FourParents

/-! Groups and the exact nine-exclusion budget of Lemma 8. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical.Frame

variable {V : Type} [Fintype V] {G : Critical V} (K : Frame G)
variable {x y z w : V} {i j k l : Idx}

@[expose] def L (z : V) : Finset Idx :=
  univ.filter fun k => ∃ x i, K.Picks x k i z

@[expose] def father (z : V) (k : Idx) : V :=
  if h : ∃ x i, K.Picks x k i z then h.choose else z

@[expose] def idx (z : V) (k : Idx) : Idx :=
  if h : ∃ x i, K.Picks x k i z then h.choose_spec.choose else k

@[expose] def group (z : V) : Finset V := K.kept.filter fun x => K.owner x = z
@[expose] def avoid (z : V) : Finset V := (K.group z).biUnion K.avoidOne

theorem memL : k ∈ K.L z ↔ ∃ x i, K.Picks x k i z := by simp [L]

theorem father_picks (hl : k ∈ K.L z) :
    K.Picks (K.father z k) k (K.idx z k) z := by
  have h := K.memL.mp hl
  unfold father idx
  rw [dite_eq_left h,dite_eq_left h]
  exact h.choose_spec.choose_spec

theorem father_of (p : K.Picks x k i z) :
    k ∈ K.L z ∧ K.father z k = x ∧ K.idx z k = i := by
  have h := K.memL.mpr (show ∃ x i, K.Picks x k i z from ⟨x,i,p⟩)
  have pick := K.father_picks h
  have eq := K.second_injection pick p
  refine ⟨h,eq,?_⟩
  rw [eq] at pick
  exact (K.unique_label pick.1 p.1).2

theorem unused (z : V) : K.L z ⊆ K.S z \ K.T z :=
  fun _ hk => (K.picks_spec (K.father_picks hk)).2.2.2

theorem slots (z : V) : (K.L z).card + (K.T z).card ≤ (K.S z).card := by
  have := card_le_card (K.unused z)
  have eq := card_sdiff_add_card_eq_card (K.touch_sub z)
  omega

theorem mem_group : x ∈ K.group z ↔ x ∈ K.kept ∧ K.owner x = z := mem_filter

theorem in_group (hx : x ∈ K.kept) : x ∈ K.group (K.owner x) := K.mem_group.mpr ⟨hx,rfl⟩

theorem self_group (hz : K.Centre z) : z ∈ K.group z :=
  K.mem_group.mpr ⟨K.centre_kept hz,K.self_owner hz⟩

theorem father_group (hz : K.Centre z) (hl : k ∈ K.L z) : K.father z k ∈ K.group z := by
  have pick := K.father_picks hl
  have owner := K.owner_eq pick
  apply K.mem_group.mpr
  refine ⟨K.mem_kept.mpr ⟨K.parent_large pick.1,?_⟩,owner⟩
  intro hd
  exact hz.1.1 (owner ▸ (K.mem_drop.mp hd).2)

theorem members (hz : K.Centre z) : K.group z = insert z ((K.L z).image (K.father z)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨h,e⟩ := K.mem_group.mp hx
    by_cases p : K.IsParent x
    · have pick := K.selected p
      rw [e] at pick
      have ⟨hl,eq,_⟩ := K.father_of pick
      exact mem_insert_of_mem (mem_image.mpr ⟨_,hl,eq⟩)
    · simp [owner,p] at e
      exact mem_insert.mpr (.inl e)
  · intro hx
    rcases mem_insert.mp hx with rfl|hs
    · exact K.self_group hz
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hs
    exact K.father_group hz hk

theorem father_inj (z : V) : Set.InjOn (K.father z) ↑(K.L z) := by
  intro k hk l hl eq
  have a := (K.father_picks hk).1
  rw [eq] at a
  exact (K.unique_label a (K.father_picks hl).1).1

theorem outside_fathers (hz : K.Centre z) : z ∉ (K.L z).image (K.father z) := by
  intro h
  obtain ⟨k,hk,eq⟩ := mem_image.mp h
  have p := (K.father_picks hk).1
  rw [eq] at p
  exact hz.2 ⟨_,_,p⟩

theorem group_size (hz : K.Centre z) : (K.group z).card = (K.L z).card + 1 := by
  rw [K.members hz,card_insert_of_notMem (K.outside_fathers hz),card_image_of_injOn (K.father_inj z)]

theorem group_five (hz : K.Centre z) : (K.group z).card ≤ 5 := by
  rw [K.group_size hz]
  exact Nat.add_le_add_right (four (K.L z)) 1

/-- Count a repeated contact separately each time, including contacts of
different parents at the same index. -/
theorem group_contacts (hz : K.Centre z) :
    ∑ y ∈ K.group z, (K.T y).card = (K.T z).card + (K.L z).card := by
  rw [K.members hz,sum_insert (K.outside_fathers hz),sum_image (K.father_inj z)]
  congr 1
  calc
    _ = ∑ _ ∈ K.L z, 1 := by
      apply sum_congr rfl
      intro k hk
      rw [(K.father_picks hk).1.2.2.2,card_singleton]
    _ = _ := by simp

theorem group_four (hz : K.Centre z) : ∑ y ∈ K.group z, (K.T y).card ≤ 4 := by
  rw [K.group_contacts hz,add_comm]
  exact (K.slots z).trans (four _)

theorem group_nine (hz : K.Centre z) :
    (K.group z).card + ∑ y ∈ K.group z, (K.T y).card ≤ 9 :=
  Nat.add_le_add (K.group_five hz) (K.group_four hz)

theorem avoid_nine (hz : K.Centre z) : (K.avoid z).card ≤ 9 := by
  calc
    _ ≤ ∑ y ∈ K.group z, (K.avoidOne y).card := card_biUnion_le
    _ ≤ ∑ y ∈ K.group z, ((K.T y).card + 1) := sum_le_sum fun y _ => K.avoid_size y
    _ = (K.group z).card + ∑ y ∈ K.group z, (K.T y).card := by simp [sum_add_distrib,add_comm]
    _ ≤ 9 := K.group_nine hz

theorem safe_one (hx : x ∉ K.avoid z) (hy : y ∈ K.group z) : x ∉ K.avoidOne y :=
  fun h => hx (mem_biUnion.mpr ⟨y,hy,h⟩)

theorem safe_other (hx : x ∈ K.kept) (h : K.owner x ≠ z) : x ∉ K.avoid z := by
  intro ha
  obtain ⟨y,hy,hit⟩ := mem_biUnion.mp ha
  have ne : x ≠ y := by
    rintro rfl
    exact h (K.mem_group.mp hy).2
  exact K.avoids (K.mem_kept.mp hx).1 ne hit

theorem simultaneous (hz : K.Centre z) (hw : K.Centre w) (j : Idx) :
    ∃ x, K.Pivot x j ∧ x ∉ K.avoid z ∧ x ∉ K.avoid w := by
  have b := (card_union_le (K.avoid z) (K.avoid w)).trans
    (Nat.add_le_add (K.avoid_nine hz) (K.avoid_nine hw))
  obtain ⟨x,hx,safe⟩ := K.fresh j _ (lt_of_le_of_lt b (by decide))
  exact ⟨x,hx,not_or.mp (mt mem_union.mpr safe)⟩

end Erdos917.Critical.Frame

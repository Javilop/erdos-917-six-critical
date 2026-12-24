module

public import FourClique

/-! The fixed three-cycles and the second injection from Lemma 6. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical.Frame

/-- Cycle the three other positions in increasing order and fix `k`. -/
@[expose] def cycle (k i : Idx) : Idx :=
  if i = k then k else
    match k with
    | 0 => if i = 1 then 2 else if i = 2 then 3 else 1
    | 1 => if i = 0 then 2 else if i = 2 then 3 else 0
    | 2 => if i = 0 then 1 else if i = 1 then 3 else 0
    | 3 => if i = 0 then 1 else if i = 1 then 2 else 0

theorem turn : ∀ k i : Idx, k ≠ i →
    cycle k i ≠ k ∧ cycle k i ≠ i ∧ cycle k (cycle k i) ≠ i := by decide

theorem turn_pair : ∀ k i j : Idx, k ≠ i → k ≠ j → i ≠ j →
    cycle k i = j ∨ cycle k j = i := by decide

theorem free_pivot (k i l : Idx) : ∃ j, j ≠ k ∧ j ≠ i ∧ j ≠ l := by
  obtain ⟨j,hj⟩ := exists_pivot {k,i,l} (by
    have := card_insert_le k {i,l}
    have b := card_insert_le i {l}
    rw [card_singleton] at b
    omega)
  exact ⟨j,by simpa using hj⟩

variable {V : Type} [Fintype V] {G : Critical V} (K : Frame G)
variable {x y z w : V} {i j k l : Idx}

@[expose] def Large (z : V) : Prop := z ∉ K.C ∧ 2 ≤ (K.S z).card
@[expose] def Parent (x : V) (k i : Idx) : Prop :=
  x ∉ K.C ∧ k ≠ i ∧ K.S x = {k,i} ∧ K.T x = {i}
@[expose] def IsParent (x : V) : Prop := ∃ k i, K.Parent x k i
@[expose] def Centre (z : V) : Prop := K.Large z ∧ ¬K.IsParent z

theorem size_two (h : K.Parent x k i) : (K.S x).card = 2 :=
  card_eq_two.mpr ⟨k,i,h.2.1,h.2.2.1⟩

theorem parent_large (h : K.Parent x k i) : K.Large x := ⟨h.1,(K.size_two h).ge⟩

theorem not_singleton (hx : K.Large x) (i : Idx) : x ∉ K.Y i := by
  intro hy
  have bound := hx.2
  simp [(K.memY.mp hy).2] at bound

theorem avoids (hx : K.Large x) (ne : x ≠ z) : x ∉ K.avoidOne z := by
  intro h
  rcases mem_insert.mp h with e|h'
  · exact ne e
  obtain ⟨i,hi,eq⟩ := mem_image.mp h'
  exact K.not_singleton hx i (eq ▸ (K.tip_spec hi).1)

theorem parent_of (hx : x ∉ K.C) (ki : k ≠ i) (hs : K.S x = {k,i}) (ht : i ∈ K.T x) :
    K.Parent x k i := by
  have sz : (K.S x).card = 2 := card_eq_two.mpr ⟨k,i,ki,hs⟩
  have small := K.short hx (by omega)
  refine ⟨hx,ki,hs,?_⟩
  ext l
  rw [mem_singleton]
  exact ⟨fun hl => card_le_one.mp (by omega : (K.T x).card ≤ 1) l hl i ht,
    fun eq => eq.symm ▸ ht⟩

theorem nonempty_parent (hx : x ∉ K.C) (hs : (K.S x).card = 2) (ht : i ∈ K.T x) :
    ∃ k, K.Parent x k i := by
  obtain ⟨k,l,ne,eq⟩ := card_eq_two.mp hs
  have mem := K.touch_sub x ht
  rw [eq,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · rw [pair_comm] at eq
    exact ⟨l,K.parent_of hx ne.symm eq ht⟩
  · exact ⟨k,K.parent_of hx ne eq ht⟩

theorem unique_label (h : K.Parent x k i) (h' : K.Parent x l j) : k = l ∧ i = j := by
  have eq : i = j := singleton_inj.mp (h.2.2.2.symm.trans h'.2.2.2)
  subst j
  have mem : k ∈ K.S x := by simp [h.2.2.1]
  rw [h'.2.2.1,mem_insert,mem_singleton] at mem
  exact ⟨mem.resolve_right h.2.1,rfl⟩

theorem parent_forced (p : K.Parent y k i) (hx : K.Pivot x j)
    (hj : j ∉ K.S y) (safe : x ∉ K.avoidOne y) :
    K.paint x j y = K.paint x j (K.v k) := by
  obtain ⟨l,hl,e⟩ := K.available hx p.1 hj safe
  have hit := mem_sdiff.mp hl
  have mem := hit.1
  have miss := hit.2
  rw [p.2.2.1,mem_insert,mem_singleton] at mem
  rw [p.2.2.2,mem_singleton] at miss
  exact (mem.resolve_right miss) ▸ e

theorem common_colour (hx : K.Pivot x j) (hy : y ∉ K.C) (hz : z ∉ K.C)
    (eq : K.paint x j y = K.paint x j z) : ¬G.adj y z := by
  intro e
  rcases K.proper hx e eq with h|h
  · exact K.other hz j h.2
  · exact K.other hy j h.1

theorem same_label (p : K.Parent y k i) (q : K.Parent z k l) : ¬G.adj y z := by
  obtain ⟨j,jk,ji,jl⟩ := free_pivot k i l
  have bound : (K.avoidOne y ∪ K.avoidOne z).card < 20 := by
    have := card_union_le (K.avoidOne y) (K.avoidOne z)
    have a := K.avoid_size y
    have b := K.avoid_size z
    have c := four (K.T y)
    have d := four (K.T z)
    omega
  obtain ⟨x,hx,safe⟩ := K.fresh j _ bound
  have s := not_or.mp (mt mem_union.mpr safe)
  have fy := K.parent_forced p hx (by simp [p.2.2.1,jk,ji]) s.1
  have fz := K.parent_forced q hx (by simp [q.2.2.1,jk,jl]) s.2
  exact K.common_colour hx p.1 q.1 (fy.trans fz.symm)

theorem parent_pivot (p : K.Parent x k i) : K.Pivot x (cycle k i) := by
  obtain ⟨a,b,_⟩ := turn k i p.2.1
  exact ⟨p.1,K.sees.mp (by simp [p.2.2.1,a,b])⟩

/-- A parent chooses one witness using its own particular deletion. -/
@[expose] def Picks (x : V) (k i : Idx) (z : V) : Prop :=
  K.Parent x k i ∧ K.spot x (cycle k i) k = z

theorem picks_spec (p : K.Picks x k i z) :
    G.adj x z ∧ K.paint x (cycle k i) z = K.paint x (cycle k i) (K.v k) ∧
    (∀ l, z ≠ K.v l) ∧ k ∈ K.S z \ K.T z := by
  obtain ⟨h,rfl⟩ := p
  have hx := K.parent_pivot h
  have hk : k ∈ K.S x := by simp [h.2.2.1]
  obtain ⟨e,eq,far,mem⟩ := K.witness hx hk
  refine ⟨e,eq,far,mem_sdiff.mpr ⟨mem,?_⟩⟩
  intro ht
  obtain ⟨y,hy,wy⟩ := (K.memT.mp ht).2
  exact K.not_singleton (K.parent_large h) k ((K.witness_unique hx hk hy wy) ▸ hy)

theorem blocked (p : K.Picks x k i z) (q : K.Parent y k l) (e : G.adj y z)
    (ne : x ≠ y) : cycle k i = l := by
  by_contra miss
  have hx := K.parent_pivot p.1
  have safe := K.avoids (K.parent_large p.1) ne
  have hj : cycle k i ∉ K.S y := by simp [q.2.2.1,(turn _ _ p.1.2.1).1,miss]
  have fy := K.parent_forced q hx hj safe
  have spec := K.picks_spec p
  exact Good.diff G (K.proper hx) e ne.symm (K.other q.1 _) (fy.trans spec.2.1.symm)

/-- Injectivity within each label, even for witnesses in `C`. -/
theorem second_injection (p : K.Picks x k i z) (q : K.Picks y k l z) : x = y := by
  by_contra ne
  have a := K.blocked p q.1 (K.picks_spec q).1 ne
  have b := K.blocked q p.1 (K.picks_spec p).1 (Ne.symm ne)
  exact (turn k i p.1.2.1).2.2 ((congrArg (cycle k) a).trans b)

theorem picks_unique (p : K.Picks x k i z) (q : K.Picks x l j w) : z = w := by
  obtain ⟨rfl,rfl⟩ := K.unique_label p.1 q.1
  exact p.2.symm.trans q.2


theorem picks_centre (p : K.Picks x k i z) (hz : z ∉ K.C) : K.Centre z := by
  obtain ⟨e,_,_,mem⟩ := K.picks_spec p
  obtain ⟨inS,outT⟩ := mem_sdiff.mp mem
  constructor
  · refine ⟨hz,?_⟩
    by_contra! h
    have pos := K.nonzero hz
    obtain ⟨a,hs⟩ := card_eq_one.mp (show (K.S z).card = 1 by omega)
    rw [hs,mem_singleton] at inS
    subst a
    have yt : z ∈ K.Y k := K.memY.mpr ⟨hz,hs⟩
    have hit : k ∈ K.T x := K.memT.mpr ⟨by simp [p.1.2.2.1],z,yt,e⟩
    rw [p.1.2.2.2,mem_singleton] at hit
    exact p.1.2.1 hit
  · rintro ⟨a,b,q⟩
    rw [q.2.2.1,mem_insert,mem_singleton] at inS
    rw [q.2.2.2,mem_singleton] at outT
    have eq := inS.resolve_right outT
    subst a
    exact K.same_label p.1 q e

@[expose] def label (x : V) : Idx := if h : K.IsParent x then h.choose else 0
@[expose] def inputIdx (x : V) : Idx :=
  if h : K.IsParent x then h.choose_spec.choose else 0

/-- Each parent belongs to its chosen witness. Other vertices represent
themselves. The definition precedes all filtering by `C`. -/
@[expose] def owner (x : V) : V :=
  if K.IsParent x then K.spot x (cycle (K.label x) (K.inputIdx x)) (K.label x) else x

theorem selected (h : K.IsParent x) :
    K.Picks x (K.label x) (K.inputIdx x) (K.owner x) := by
  constructor
  · unfold label inputIdx
    rw [dite_eq_left h,dite_eq_left h]
    exact h.choose_spec.choose_spec
  · simp [owner,h]

theorem owner_eq (p : K.Picks x k i z) : K.owner x = z :=
  K.picks_unique (K.selected ⟨k,i,p.1⟩) p

theorem self_owner (h : K.Centre z) : K.owner z = z := by simp [owner,h.2]

@[expose] def dropped : Finset V :=
  univ.filter fun x => K.IsParent x ∧ K.owner x ∈ K.C

@[expose] def kept : Finset V :=
  univ.filter fun x => K.Large x ∧ x ∉ K.dropped

theorem mem_drop : x ∈ K.dropped ↔ K.IsParent x ∧ K.owner x ∈ K.C := by simp [dropped]
theorem mem_kept : x ∈ K.kept ↔ K.Large x ∧ x ∉ K.dropped := by simp [kept]

theorem dropped_bound : K.dropped.card ≤ 4 * K.C.card := by
  have bound : K.dropped.card ≤ ((univ : Finset Idx) ×ˢ K.C).card := by
    apply card_le_card_of_injOn (fun x => (K.label x,K.owner x))
    · intro x hx
      exact mem_product.mpr ⟨mem_univ _,(K.mem_drop.mp hx).2⟩
    intro x hx y hy eq
    obtain ⟨labelEq,ownerEq⟩ := Prod.mk.inj eq
    have a := K.selected (K.mem_drop.mp hx).1
    have b := K.selected (K.mem_drop.mp hy).1
    rw [labelEq,ownerEq] at a
    exact K.second_injection a b
  simpa [card_product,Idx] using bound

theorem owner_centre (hx : x ∈ K.kept) : K.Centre (K.owner x) := by
  obtain ⟨large,nd⟩ := K.mem_kept.mp hx
  by_cases hp : K.IsParent x
  · exact K.picks_centre (K.selected hp) (fun h => nd (K.mem_drop.mpr ⟨hp,h⟩))
  · simpa [owner,hp] using (show K.Centre x from ⟨large,hp⟩)

theorem centre_kept (hz : K.Centre z) : z ∈ K.kept :=
  K.mem_kept.mpr ⟨hz.1,fun h => hz.2 (K.mem_drop.mp h).1⟩

theorem no_touches_at_two (hz : K.Centre z) (hs : (K.S z).card = 2) : K.T z = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i ht
  obtain ⟨k,p⟩ := K.nonempty_parent hz.1.1 hs ht
  exact hz.2 ⟨k,i,p⟩

end Erdos917.Critical.Frame

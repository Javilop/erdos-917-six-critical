module

public import FourGroups

/-! The ordinary and particular deletions and all three forbidden patterns. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical.Frame

variable {V : Type} [Fintype V] {G : Critical V} (K : Frame G)
variable {x y z w : V} {i j k l : Idx}

/-- The mask `R(j)` of Lemma 8. A used label is still available precisely
when its parent touches the pivot. -/
@[expose] def R (z : V) (j : Idx) : Finset Idx :=
  (K.S z \ K.T z).filter fun k => k ∈ K.L z → K.idx z k = j

@[expose] def HasLabel (y : V) (k : Idx) : Prop := ∃ i, K.Parent y k i
@[expose] def Forces (y : V) (j k : Idx) : Prop :=
  j ∉ K.S y ∧ (K.HasLabel y k ∨ (K.Centre y ∧ K.R y j = {k}))

@[expose] def F (y : V) : Finset Idx := univ.filter fun k => ∃ j, K.Forces y j k
@[expose] def Special (z : V) (k : Idx) : Prop :=
  K.Centre z ∧ k ∈ K.F z ∧ k ∈ K.L z

@[expose] def Forbidden (z w : V) : Prop :=
  (∃ j k, K.Forces z j k ∧ K.Forces w j k) ∨
  (∃ k, K.Special z k ∧ K.HasLabel w k) ∨
  (∃ k, K.HasLabel z k ∧ K.Special w k) ∨
  (∃ k, K.Special z k ∧ K.Special w k)

theorem memR : k ∈ K.R z j ↔ k ∈ K.S z \ K.T z ∧ (k ∈ K.L z → K.idx z k = j) := mem_filter
theorem memF : k ∈ K.F y ↔ ∃ j, K.Forces y j k := by simp [F]

theorem parent_rule (p : K.Parent y k i) (hj : j ∉ K.S y) : K.Forces y j k :=
  ⟨hj,.inl ⟨i,p⟩⟩

theorem parent_indices (p : K.Parent y k i) : K.F y = {k} := by
  ext l
  rw [mem_singleton,K.memF]
  constructor
  · rintro ⟨j,_,(⟨a,q⟩|⟨h,_⟩)⟩
    · exact (K.unique_label q p).1
    · exact (h.2 ⟨k,i,p⟩).elim
  · rintro rfl
    exact ⟨_,K.parent_rule p (K.sees.mpr (K.parent_pivot p).2)⟩

theorem centre_rule (hz : K.Centre z) :
    K.Forces z j k ↔ j ∉ K.S z ∧ K.R z j = {k} := by
  constructor
  · rintro ⟨hj,(⟨i,p⟩|⟨_,h⟩)⟩
    · exact (hz.2 ⟨k,i,p⟩).elim
    · exact ⟨hj,h⟩
  · exact fun h => ⟨h.1,.inr ⟨hz,h.2⟩⟩

theorem forced_missing (hf : K.Forces y j k) : k ∈ K.S y \ K.T y := by
  rcases hf.2 with ⟨i,p⟩|⟨_,h⟩
  · simp [p.2.2.1,p.2.2.2,p.2.1]
  · exact (K.memR.mp (show k ∈ K.R y j by simp [h])).1

theorem forced_ne (hf : K.Forces y j k) : k ≠ j :=
  fun eq => hf.1 (eq ▸ (mem_sdiff.mp (K.forced_missing hf)).1)

theorem centre_palette (hz : K.Centre z) (hj : j ∉ K.S z) (hx : K.Pivot x j)
    (safe : x ∉ K.avoid z) :
    ∃ k ∈ K.R z j, K.paint x j z = K.paint x j (K.v k) := by
  obtain ⟨k,hit,col⟩ := K.available hx hz.1.1 hj (K.safe_one safe (K.self_group hz))
  refine ⟨k,K.memR.mpr ⟨hit,?_⟩,col⟩
  intro hl
  by_contra ne
  have pick := K.father_picks hl
  have jk : j ≠ k := fun e => hj (e.symm ▸ (mem_sdiff.mp hit).1)
  have miss : j ∉ K.S (K.father z k) := by simp [pick.1.2.2.1,jk,Ne.symm ne]
  have fy := K.parent_forced pick.1 hx miss (K.safe_one safe (K.father_group hz hl))
  exact K.common_colour hx pick.1.1 hz.1.1 (fy.trans col.symm) (K.picks_spec pick).1

theorem nonempty_R (hz : K.Centre z) (hj : j ∉ K.S z) : (K.R z j).Nonempty := by
  obtain ⟨x,hx,safe⟩ := K.fresh j _ (lt_of_le_of_lt (K.avoid_nine hz) (by decide))
  obtain ⟨k,hk,_⟩ := K.centre_palette hz hj hx safe
  exact ⟨k,hk⟩

/-- All claims of forcing are consequences of the graph hypotheses for
every admissible deletion, with the original touches left unchanged. -/
theorem forced_colour (hy : y ∈ K.kept) (hf : K.Forces y j k) (hx : K.Pivot x j)
    (safe : x ∉ K.avoid (K.owner y)) : K.paint x j y = K.paint x j (K.v k) := by
  rcases hf.2 with ⟨i,p⟩|⟨hz,eq⟩
  · exact K.parent_forced p hx hf.1 (K.safe_one safe (K.in_group hy))
  · rw [K.self_owner hz] at safe
    obtain ⟨a,ha,col⟩ := K.centre_palette hz hf.1 hx safe
    rw [eq,mem_singleton] at ha
    exact ha ▸ col

/-- Exclusion 1 works even within one group. -/
theorem common_pivot (hy : y ∈ K.kept) (hw : w ∈ K.kept)
    (a : K.Forces y j k) (b : K.Forces w j k) : ¬G.adj y w := by
  obtain ⟨x,hx,sy,sw⟩ := K.simultaneous (K.owner_centre hy) (K.owner_centre hw) j
  exact K.common_colour hx (K.mem_kept.mp hy).1.1 (K.mem_kept.mp hw).1.1
    ((K.forced_colour hy a hx sy).trans (K.forced_colour hw b hx sw).symm)

theorem ordinary (h : K.Special z k) : K.Forces z (K.idx z k) k := by
  obtain ⟨j,hj⟩ := K.memF.mp h.2.1
  have eq := ((K.centre_rule h.1).mp hj).2
  have hit : k ∈ K.R z j := by simp [eq]
  rw [(K.memR.mp hit).2 h.2.2]
  exact hj

/-- The pivot here need not be outside the centre's own missing mask.
We use its actual colour in the parent's original deletion, not a second
ordinary forcing assertion. -/
theorem particular (hz : K.Centre z) (hl : k ∈ K.L z) (hw : w ∈ K.kept)
    (different : z ≠ K.owner w) (hf : K.Forces w (cycle k (K.idx z k)) k) :
    ¬G.adj z w := by
  have pick := K.father_picks hl
  have xh := (K.mem_group.mp (K.father_group hz hl)).1
  have ne : K.owner (K.father z k) ≠ K.owner w := by rw [K.owner_eq pick]; exact different
  have hx := K.parent_pivot pick.1
  have col := K.forced_colour hw hf hx (K.safe_other xh ne)
  exact K.common_colour hx hz.1.1 (K.mem_kept.mp hw).1.1
    ((K.picks_spec pick).2.1.trans col.symm)

/-- Exclusion 2. At least one of the two pivots misses the other
parent's two-element mask. -/
theorem special_parent (h : K.Special z k) (hw : w ∈ K.kept) (p : K.Parent w k i)
    (different : z ≠ K.owner w) : ¬G.adj z w := by
  have f := K.ordinary h
  by_cases same : K.idx z k = i
  · apply K.particular h.1 h.2.2 hw different
    apply K.parent_rule p
    have a := turn k i p.2.1
    simp [p.2.2.1,same,a.1,a.2.1]
  · exact K.common_pivot (K.centre_kept h.1) hw f
      (K.parent_rule p (by simp [p.2.2.1,(K.forced_ne f).symm,same]))

/-- Exclusion 3. The cycle on the complement of `k` connects distinct
ordinary pivots in at least one of the two directions. -/
theorem special_centres (a : K.Special z k) (b : K.Special w k) (ne : z ≠ w) :
    ¬G.adj z w := by
  have f := K.ordinary a
  have g := K.ordinary b
  by_cases eq : K.idx z k = K.idx w k
  · rw [eq] at f
    exact K.common_pivot (K.centre_kept a.1) (K.centre_kept b.1) f g
  rcases turn_pair k _ _ (K.forced_ne f) (K.forced_ne g) eq with e|e
  · exact K.particular a.1 a.2.2 (K.centre_kept b.1) (by rw [K.self_owner b.1]; exact ne)
      (by rw [e]; exact g)
  · intro edge
    exact K.particular b.1 b.2.2 (K.centre_kept a.1) (by rw [K.self_owner a.1]; exact ne.symm)
      (by rw [e]; exact f) (G.symm edge)

theorem forbidden_nonedge (hz : z ∈ K.kept) (hw : w ∈ K.kept)
    (different : K.owner z ≠ K.owner w) (bad : K.Forbidden z w) : ¬G.adj z w := by
  rcases bad with ⟨_,_,a,b⟩|⟨k,a,i,p⟩|⟨k,⟨i,p⟩,b⟩|⟨k,a,b⟩
  · exact K.common_pivot hz hw a b
  · rw [K.self_owner a.1] at different
    exact K.special_parent a hw p different
  · rw [K.self_owner b.1] at different
    exact fun e => K.special_parent b hz p different.symm (G.symm e)
  · rw [K.self_owner a.1,K.self_owner b.1] at different
    exact K.special_centres a b different

end Erdos917.Critical.Frame

module

public import FourShape

/-! Every real group is an admissible shape. Equality of all masks, forbidden tests and residuals. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical.Frame

variable {V : Type} [Fintype V] {G : Critical V} (K : Frame G)
variable {x y z w : V} {i j k l : Idx}
variable (A : K.Allocation)

@[expose] def shape (z : V) : Shape :=
  ⟨K.S z,K.T z,K.L z,K.idx z,fun i => (K.symbols A i ∩ K.group z).card⟩

@[expose] def node (z : V) : Option Idx → V
  | none => z
  | some k => K.father z k

theorem node_label : some k ∈ (K.shape A z).nodes ↔ k ∈ K.L z := by
  simp [Shape.nodes,shape]

theorem sum_nodes {M : Type} [AddCommMonoid M] (hz : K.Centre z) (f : V → M) :
    ∑ a ∈ (K.shape A z).nodes, f (K.node z a) = ∑ x ∈ K.group z, f x := by
  rw [Shape.nodes,sum_insert (by simp),sum_image (by exact Option.some_injective _ |>.injOn),
    K.members hz,sum_insert (K.outside_fathers hz),sum_image (K.father_inj z)]
  rfl

variable {a b : Option Idx}

theorem node_mask (ha : a ∈ (K.shape A z).nodes) :
    (K.shape A z).mask a = K.S (K.node z a) := by
  cases a with
  | none => rfl
  | some k => exact (K.father_picks ((K.node_label A).mp ha)).1.2.2.1.symm

theorem node_hit (ha : a ∈ (K.shape A z).nodes) :
    (K.shape A z).hit a = K.T (K.node z a) := by
  cases a with
  | none => rfl
  | some k => exact (K.father_picks ((K.node_label A).mp ha)).1.2.2.2.symm

theorem node_parent (hz : K.Centre z) (ha : a ∈ (K.shape A z).nodes) (k : Idx) :
    a = some k ↔ K.HasLabel (K.node z a) k := by
  cases a with
  | none =>
    exact ⟨fun h => (nomatch h),fun ⟨i,p⟩ => (hz.2 ⟨k,i,p⟩).elim⟩
  | some l =>
    have p := (K.father_picks ((K.node_label A).mp ha)).1
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ ⟨_,p⟩,fun ⟨_,q⟩ => (K.unique_label p q).1⟩

theorem node_centre (hz : K.Centre z) (ha : a ∈ (K.shape A z).nodes) :
    a = none ↔ K.Centre (K.node z a) := by
  cases a with
  | none => exact ⟨fun _ => hz,fun _ => rfl⟩
  | some l =>
    have p := (K.father_picks ((K.node_label A).mp ha)).1
    exact ⟨fun h => (nomatch h),fun h => (h.2 ⟨_,_,p⟩).elim⟩

theorem node_forces (hz : K.Centre z) (ha : a ∈ (K.shape A z).nodes) (j k : Idx) :
    (K.shape A z).Forces a j k ↔ K.Forces (K.node z a) j k := by
  rw [Shape.Forces,K.node_mask A ha,K.node_parent A hz ha,Forces]
  have iff : (a = none ∧ (K.shape A z).R j = {k}) ↔
      (K.Centre (K.node z a) ∧ K.R (K.node z a) j = {k}) := by
    rw [← K.node_centre A hz ha]
    exact and_congr_right (fun eq => by subst a; rfl)
  rw [iff]

theorem node_F (hz : K.Centre z) (ha : a ∈ (K.shape A z).nodes) :
    (K.shape A z).F a = K.F (K.node z a) := by
  ext k
  simp [Shape.F,K.memF,K.node_forces A hz ha]

theorem node_special (hz : K.Centre z) (ha : a ∈ (K.shape A z).nodes) (k : Idx) :
    (K.shape A z).Special a k ↔ K.Special (K.node z a) k := by
  rw [Shape.Special,Special,← K.node_centre A hz ha]
  exact and_congr_right (fun eq => by subst a; rw [K.node_F A hz ha]; rfl)

theorem node_forbidden (hz : K.Centre z) (hw : K.Centre w)
    (ha : a ∈ (K.shape A z).nodes) (hb : b ∈ (K.shape A w).nodes) :
    (K.shape A z).Forbidden (K.shape A w) a b ↔ K.Forbidden (K.node z a) (K.node w b) := by
  simp only [Shape.Forbidden,Forbidden,K.node_forces A hz ha,K.node_forces A hw hb,
    K.node_special A hz ha,K.node_special A hw hb,K.node_parent A hz ha,K.node_parent A hw hb]


theorem node_contacts (hz : K.Centre z) (i : Idx) :
    (K.shape A z).contacts i = (K.contacts z i).card := by
  have row : K.contacts z i = (K.group z).filter fun y => i ∈ K.T y := by
    ext y
    rw [K.mem_contacts,mem_filter]
  rw [row]
  calc
    _ = ∑ a ∈ (K.shape A z).nodes, (if i ∈ (K.shape A z).hit a then 1 else 0 : ℕ) := by
      rw [sum_boole,Nat.cast_id,Shape.contacts]
    _ = ∑ a ∈ (K.shape A z).nodes, (if i ∈ K.T (K.node z a) then 1 else 0 : ℕ) :=
      sum_congr rfl fun _ ha => by simp only [K.node_hit A ha]
    _ = ∑ y ∈ K.group z, (if i ∈ K.T y then 1 else 0 : ℕ) :=
      K.sum_nodes A hz (fun y => if i ∈ K.T y then 1 else 0)
    _ = _ := by rw [sum_boole,Nat.cast_id]

theorem node_singles (hz : K.Centre z) (i : Idx) :
    (K.shape A z).singles i = (A.chosen i ∩ K.group z).card := by
  rw [Shape.singles,K.node_contacts A hz,← K.completion A]
  exact Nat.add_sub_cancel _ _

theorem node_valid (hz : K.Centre z) : (K.shape A z).Valid := by
  refine ⟨hz.1.2,K.touch_sub z,K.no_touches_at_two hz,K.unused z,?_,?_,?_⟩
  · intro k
    change k ∈ K.L z ↔ K.idx z k ≠ k
    constructor
    · exact fun h => (K.father_picks h).1.2.1.symm
    · intro h
      by_contra no
      have nd := mt K.memL.mpr no
      exact h (by simp [idx,nd])
  · exact fun _ hj => K.nonempty_R hz hj
  intro i
  rw [K.node_contacts A hz,← K.completion A]
  exact Nat.le_add_left _ _

@[expose] def edgeRate (r : Row) (z w : V) : ℕ := r.b (K.key z w)

@[expose] def rawResidual (r : Row) (z w : V) : ℕ :=
  if (K.S z).card ≤ (K.S w).card then K.residual r.p (K.edgeRate r) z w else 0

theorem node_price (r : Row) (hz : K.Centre z) (hw : K.Centre w)
    (ha : a ∈ (K.shape A z).nodes) (hb : b ∈ (K.shape A w).nodes) :
    (K.shape A z).price (K.shape A w) r a b = K.price r.p (K.node z a) (K.node w b) := by
  simp only [Shape.price,price,K.node_F A hz ha,K.node_F A hw hb,K.node_mask A ha,
    K.node_mask A hb,K.node_hit A ha,K.node_hit A hb]

theorem node_residual (r : Row) (hz : K.Centre z) (hw : K.Centre w)
    (ha : a ∈ (K.shape A z).nodes) (hb : b ∈ (K.shape A w).nodes) :
    (K.shape A z).residual (K.shape A w) r a b =
      K.rawResidual r (K.node z a) (K.node w b) := by
  simp only [Shape.residual,rawResidual,residual,K.node_price A r hz hw ha hb,
    K.node_forbidden A hz hw ha hb,K.node_mask A ha,K.node_mask A hb,
    edgeRate,Shape.key,key]

end Erdos917.Critical.Frame

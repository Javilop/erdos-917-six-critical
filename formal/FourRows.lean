module

public import FourPayment

/-! The two integer rows of Lemma 8, including the edge substitution for (9). -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

inductive Row | B | C

namespace Row

@[expose] def pick {α : Type} (r : Row) (x y : α) : α := match r with
  | .B => x
  | .C => y

@[expose] def c (r : Row) (k : ℕ) : ℤ :=
  match k with
  | 110 => r.pick (-84) (-732)
  | 111 => r.pick (-57) (-696)
  | 120 => r.pick (-420) (-1182)
  | 121 => r.pick (-378) (-1254)
  | 130 => r.pick (-120) (727)
  | 131 => r.pick (-66) (842)
  | 141 => r.pick (126) (2751)
  | 220 => r.pick (339) (936)
  | 221 => r.pick (360) (1461)
  | 222 => r.pick (225) (864)
  | 231 => r.pick (1404) (5127)
  | 232 => r.pick (1122) (4608)
  | 242 => r.pick (1924) (6894)
  | 332 => r.pick (669) (2251)
  | 333 => r.pick (522) (1912)
  | 343 => r.pick (1466) (3918)
  | 444 => r.pick (732) (1470)
  | _ => 0

@[expose] def b (r : Row) (k : ℕ) : ℕ :=
  match k with
  | 221 => r.pick (150) (705)
  | 222 => r.pick (60) (216)
  | 231 => r.pick (324) (1468)
  | 232 => r.pick (324) (2014)
  | 242 => r.pick (324) (2022)
  | 332 => r.pick (156) (339)
  | 333 => r.pick (162) (863)
  | 343 => r.pick (312) (1266)
  | _ => 0

@[expose] def u (r : Row) : ℕ := r.pick 324 2022
@[expose] def p (r : Row) (s : ℕ) : ℕ := match s with
  | 2 => r.pick 324 2022
  | 3 => r.pick 324 1266
  | _ => 0

@[expose] def singletonKey (k : ℕ) : Prop := k = 121 ∨ k = 131 ∨ k = 141
@[expose] def full (r : Row) (k : ℕ) : ℕ := if singletonKey k then r.u else r.b k

theorem u_max (r : Row) : r.u ≤ 2022 := by cases r <;> decide

theorem p_max (r : Row) (s : ℕ) : r.p s ≤ 2022 := by
  unfold p
  split <;> cases r <;> decide

theorem b_max (r : Row) (k : ℕ) : r.b k ≤ 2022 := by
  unfold b
  split <;> cases r <;> decide

theorem b_low (r : Row) (k : ℕ) (h : k < 200) : r.b k = 0 := by
  unfold b
  split <;> first | rfl | omega

theorem c_limits (r : Row) (k : ℕ) : -1254 ≤ r.c k ∧ r.c k ≤ 6894 := by
  unfold c
  split <;> cases r <;> decide

theorem full_max (r : Row) (k : ℕ) : r.full k ≤ 2022 := by
  unfold full
  split
  · exact r.u_max
  · exact r.b_max k

end Row

namespace Frame

variable {V : Type} [Fintype V] {G : Critical V} (K : Frame G)
variable {x y z w : V} {i j k l : Idx}

@[expose] def key (z w : V) : ℕ :=
  100 * (K.S z).card + 10 * (K.S w).card + (K.S z ∩ K.S w).card

@[expose] def pair (c : ℕ → ℤ) (b : ℕ → ℕ) (z w : V) : ℤ :=
  if (K.S z).card ≤ (K.S w).card then
    c (K.key z w) - (if G.adj z w then (b (K.key z w) : ℤ) else 0)
  else 0

@[expose] def delta (c : ℕ → ℤ) (b : ℕ → ℕ) (u : ℕ) : ℤ :=
  (∑ z ∈ univ \ K.C, ∑ w ∈ univ \ K.C, K.pair c b z w) - (u : ℤ) * K.U

theorem pair_limits (r : Row) (z w : V) :
    -3276 ≤ K.pair r.c r.full z w ∧ K.pair r.c r.full z w ≤ 6894 := by
  have a := r.c_limits (K.key z w)
  have b := r.full_max (K.key z w)
  unfold pair
  split_ifs <;> omega


theorem in_side (hw : w ∉ K.C) :
    w ∈ K.side i ↔ i ∈ K.S w ∧ 2 ≤ (K.S w).card := by
  rw [K.mem_side]
  constructor
  · rintro ⟨_,hi,ny⟩
    refine ⟨hi,?_⟩
    by_contra! h
    have := K.nonzero hw
    obtain ⟨a,hs⟩ := card_eq_one.mp (show (K.S w).card = 1 by omega)
    rw [hs,mem_singleton] at hi
    exact ny (K.memY.mpr ⟨hw,hi.symm ▸ hs⟩)
  · exact fun h => ⟨hw,h.1,K.not_singleton ⟨hw,h.2⟩ i⟩

theorem key_iff (hz : z ∉ K.C) (hw : w ∉ K.C) :
    Row.singletonKey (K.key z w) ↔ ∃ i, z ∈ K.Y i ∧ w ∈ K.side i := by
  have b := four (K.S w)
  have c := four (K.S z ∩ K.S w)
  unfold Row.singletonKey key
  constructor
  · intro key
    have one : (K.S z).card = 1 := by omega
    have two : 2 ≤ (K.S w).card := by omega
    have common : (K.S z ∩ K.S w).card = 1 := by omega
    obtain ⟨i,hi⟩ := card_eq_one.mp one
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (K.S z ∩ K.S w).card by omega)
    obtain ⟨inZ,inW⟩ := mem_inter.mp ha
    rw [hi,mem_singleton] at inZ
    exact ⟨i,K.memY.mpr ⟨hz,hi⟩,(K.in_side hw).mpr ⟨inZ ▸ inW,two⟩⟩
  · rintro ⟨i,hy,hs⟩
    obtain ⟨hit,two⟩ := (K.in_side hw).mp hs
    have sub : K.S z ⊆ K.S w := by rw [(K.memY.mp hy).2]; exact singleton_subset_iff.mpr hit
    rw [inter_eq_left.mpr sub,(K.memY.mp hy).2,card_singleton]
    omega

@[expose] def counted (z w : V) (i : Idx) : Prop :=
  z ∈ K.Y i ∧ w ∈ K.side i ∧ G.adj w z

theorem edge_indicator (hz : z ∉ K.C) (hw : w ∉ K.C) :
    (if Row.singletonKey (K.key z w) ∧ G.adj z w then 1 else 0 : ℕ) =
      ∑ i, if K.counted z w i then 1 else 0 := by
  split
  next yes =>
    obtain ⟨i,hy,hs⟩ := (K.key_iff hz hw).mp yes.1
    have a : K.counted z w i := ⟨hy,hs,G.symm yes.2⟩
    rw [sum_eq_single i,ite_eq_left a]
    · intro j _ ne
      apply ite_eq_right
      intro h
      exact ne (singleton_inj.mp ((K.memY.mp h.1).2.symm.trans (K.memY.mp hy).2))
    · simp
  next no =>
    symm
    apply sum_eq_zero
    intro i _
    exact ite_eq_right fun h => no ⟨(K.key_iff hz hw).mpr ⟨i,h.1,h.2.1⟩,G.symm h.2.2⟩

theorem edge_i (i : Idx) :
    K.e i = ∑ w ∈ univ \ K.C, ∑ z ∈ univ \ K.C, if K.counted z w i then 1 else 0 := by
  have sub : K.side i ⊆ univ \ K.C :=
    fun _ hw => mem_sdiff.mpr ⟨mem_univ _,(K.mem_side.mp hw).1⟩
  have row (w : V) (hw : w ∈ K.side i) :
      K.links i w = (univ \ K.C).filter fun z => K.counted z w i := by
    ext z
    rw [K.mem_links,mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨⟨mem_univ _,(K.memY.mp h.1).1⟩,h.1,hw,h.2⟩,fun h => ⟨h.2.1,h.2.2.2⟩⟩
  unfold e
  refine Eq.trans ?_ (sum_subset sub ?_)
  · apply sum_congr rfl
    intro w hw
    rw [row w hw,sum_boole,Nat.cast_id]
  · intro w _ hn
    apply sum_eq_zero
    exact fun _ _ => ite_eq_right fun h => hn h.2.1

theorem edge_U : K.U = ∑ z ∈ univ \ K.C, ∑ w ∈ univ \ K.C,
    (if Row.singletonKey (K.key z w) ∧ G.adj z w then 1 else 0 : ℕ) := by
  unfold U
  simp_rw [K.edge_i]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro w hw
  rw [sum_comm]
  apply sum_congr rfl
  intro z hz
  exact (K.edge_indicator (mem_sdiff.mp hz).2 (mem_sdiff.mp hw).2).symm


theorem replace_u (r : Row) (hz : z ∉ K.C) (hw : w ∉ K.C) :
    K.pair r.c r.b z w - (r.u : ℤ) *
      ((if Row.singletonKey (K.key z w) ∧ G.adj z w then 1 else 0 : ℕ) : ℤ) =
    K.pair r.c r.full z w := by
  by_cases h : Row.singletonKey (K.key z w)
  · obtain ⟨i,hy,hs⟩ := (K.key_iff hz hw).mp h
    have order : (K.S z).card ≤ (K.S w).card := by
      rw [(K.memY.mp hy).2,card_singleton]
      exact Nat.le_trans (by decide : 1 ≤ 2) ((K.in_side hw).mp hs).2
    have low : K.key z w < 200 := by unfold Row.singletonKey at h; omega
    by_cases edge : G.adj z w <;> simp [pair,order,Row.full,h,edge,r.b_low _ low]
  · simp [pair,Row.full,h]

/-- `u U` is exactly the additional edge deduction on 121, 131 and 141.
Both sums still include the diagonal and all vertices outside `C`. -/
theorem delta_eq (r : Row) :
    K.delta r.c r.b r.u =
      ∑ z ∈ univ \ K.C, ∑ w ∈ univ \ K.C, K.pair r.c r.full z w := by
  rw [delta,K.edge_U]
  simp only [Nat.cast_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ hz => sum_congr rfl fun _ hw =>
    K.replace_u r (mem_sdiff.mp hz).2 (mem_sdiff.mp hw).2

end Frame
end Erdos917.Critical

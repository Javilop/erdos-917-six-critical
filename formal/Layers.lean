module

public import Column

/-! Discrete integration of the rank inequalities over level sets. -/
public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical
variable {V : Type} [Fintype V] (G : Critical V) {a b c : V}

omit [Fintype V] in
theorem miss_sum (U B : Finset V) :
    G.miss U B = ∑ x ∈ U, G.defect B x := by
  unfold miss Bridge.Missing
  rw [Fintype.card_subtype, card_filter,Fintype.sum_prod_type]
  change (∑ x : U, ∑ y : B, if ¬G.adj x.val y.val then 1 else 0) = _
  simp only [defect,card_filter]
  rw [← sum_coe_sort U (fun x => ∑ i ∈ B, if ¬G.adj x i then 1 else 0)]
  refine sum_congr rfl fun x _ => ?_
  exact sum_coe_sort B (fun y => if ¬G.adj x.val y then 1 else 0)

omit [Fintype V] in
theorem miss_symm (U B : Finset V) :
    G.miss U B = G.miss B U := by
  rw [G.miss_sum, G.miss_sum]
  simp only [defect,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    if_congr (not_congr ⟨G.symm,G.symm⟩) rfl rfl

omit [Fintype V] in
theorem miss_split {A U : Finset V} (h : A ⊆ U) (B : Finset V) :
    G.miss (U \ A) B + G.miss A B = G.miss U B := by
  simp only [G.miss_sum]
  exact sum_sdiff h

/-- All clipped row demands in any set fit in its available neighbourhood. -/
theorem rank_layers (tri : G.Triangle a b c)
    {B : Finset V} (ind : G.Independent B) (sub : B ⊆ G.Y b a c)
    {d : ℕ} (hd : d = 2 * B.card - (G.X b a c).card)
    {S : Finset V} (ss : S ⊆ G.Y a b c) :
    ∑ r ∈ S, (d - G.defect B r) ≤ (G.touch S a b c).card * d := by
  let T := S.filter fun r => G.defect B r ≤ d
  have ts : T ⊆ S := filter_subset _ _
  have subT : T ⊆ G.Y a b c := ts.trans ss
  have rank := G.rank_touch tri subT sub
  have bd := G.independent_touch ind sub
  rw [← hd] at bd
  have mono : G.touch T a b c ⊆ G.touch S a b c := by
    intro w h
    obtain ⟨hw,x,hx,e⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨hw,x,ts hx,e⟩
  have tr : (T.card - (G.touch S a b c).card) * d ≤ G.miss T B :=
    (Nat.mul_le_mul (Nat.sub_le_sub_left (card_le_card mono) T.card) bd).trans rank
  have drop : ∑ r ∈ T, (d - G.defect B r) = ∑ r ∈ S, (d - G.defect B r) := by
    apply sum_subset ts
    intro r hr hn
    have h : ¬ G.defect B r ≤ d := fun he => hn (mem_filter.mpr ⟨hr,he⟩)
    omega
  have eq : ∑ r ∈ T, (d - G.defect B r) + G.miss T B = T.card*d := by
    rw [G.miss_sum, ← sum_add_distrib]
    apply sum_const_nat
    intro r hr
    exact Nat.sub_add_cancel (mem_filter.mp hr).2
  rw [Nat.sub_mul] at tr
  omega

omit [Fintype V] in
theorem layers (S : Finset V) (w p : V → ℕ) {L : ℕ}
    (bound : ∀ i ∈ S, p i ≤ L) :
    ∑ i ∈ S, w i * p i = ∑ k ∈ range L, ∑ i ∈ S with k < p i, w i := by
  simp only [sum_filter]
  rw [sum_comm (s := range L)]
  refine sum_congr rfl fun i hi => ?_
  have h : (range L).filter (fun k => k < p i) = range (p i) := by
    ext k
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun hk => ⟨lt_of_lt_of_le hk (bound i hi),hk⟩⟩
  rw [← sum_filter,h,sum_const,card_range,smul_eq_mul,Nat.mul_comm]

theorem weighted_rank (tri : G.Triangle a b c)
    {B U : Finset V} (ind : G.Independent B) (sub : B ⊆ G.Y b a c)
    {d : ℕ} (hd : d = 2 * B.card - (G.X b a c).card)
    (su : U ⊆ G.Y a b c) {L : ℕ} (p q : V → ℕ)
    (hp : ∀ r ∈ U, p r ≤ L) (hq : ∀ w ∈ G.X a b c, q w ≤ L)
    (price : ∀ r ∈ U, ∀ w ∈ G.X a b c, G.adj r w → p r ≤ q w) :
    ∑ r ∈ U, (d - G.defect B r) * p r ≤ ∑ w ∈ G.X a b c, d * q w := by
  rw [layers U (fun r => d-G.defect B r) p hp,
      layers (G.X a b c) (fun _ => d) q hq]
  refine sum_le_sum fun k _ => ?_
  let S := U.filter fun i => k < p i
  have hS : S ⊆ G.Y a b c := (filter_subset _ _).trans su
  have inc : G.touch S a b c ⊆ (G.X a b c).filter fun w => k < q w := by
    intro w h
    obtain ⟨hw,r,hr,e⟩ := mem_filter.mp h
    obtain ⟨hr',pr⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨hw,lt_of_lt_of_le pr (price r hr' w hw e)⟩
  rw [sum_const,smul_eq_mul]
  exact (G.rank_layers tri ind sub hd hS).trans (Nat.mul_le_mul_right d (card_le_card inc))

end Erdos917.Critical

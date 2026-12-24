module

public import Price

/-! A bound with two distinguished independent sets. -/
public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical
variable {V : Type} [Fintype V] (G : Critical V) {a b c : V}

omit [Fintype V] in
theorem cost_sum (d : ℕ) {U A : Finset V} (ha : A ⊆ U) (B : Finset V) :
    U.card * d^3 + (∑ r ∈ U, d * G.receive d U A B r) + d^2 * (2 * G.miss A B)
      ≤ (∑ r ∈ U, (d - G.defect B r) * G.pay d A B r) + d^2 * (4 * G.miss U B) := by
  have h := Finset.sum_le_sum (s := U) (fun r hr => G.cost d U A B r hr)
  have he : U.filter (fun r => r ∈ A) = A := by
    ext x; exact (mem_filter.trans ⟨And.right,fun hx => ⟨ha hx,hx⟩⟩)
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
      ← sum_filter, he, ← Finset.mul_sum, ← G.miss_sum, sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← G.miss_sum] at h
  rw [← Finset.mul_sum]
  exact h

theorem counted (d : ℕ) {U A : Finset V} (ha : A ⊆ U) (B : Finset V)
    (hu : U ⊆ G.X a b c)
    (ineq : (∑ r ∈ U, (d - G.defect B r)*G.pay d A B r) ≤
             ∑ w ∈ G.X a b c, d * G.receive d U A B w) :
    2 * U.card * d + 2 * G.miss A B ≤ (G.X a b c).card * d + 4 * G.miss U B ∨ d=0 := by
  by_cases hd : d=0
  · exact Or.inr hd
  left
  let X := G.X a b c
  have eq : ∑ w ∈ X \ U, d * G.receive d U A B w = (X.card-U.card) * d^3 := by
    rw [← card_sdiff_of_subset hu]
    refine sum_const_nat fun w hw => ?_
    have hw' : w ∉ U := (mem_sdiff.mp hw).2
    simp only [receive,ite_eq_right hw']
    ring
  have eq' := sum_sdiff (f := fun w => d * G.receive d U A B w) hu
  rw [← eq'] at ineq
  rw [eq] at ineq
  have main := (G.cost_sum d ha B).trans (Nat.add_le_add_right ineq _)
  have hn : U.card ≤ X.card := card_le_card hu
  have ht := Nat.sub_add_cancel hn
  change _ ≤ X.card * d + _
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (Nat.pos_of_ne_zero hd) (n:=2))
  have hs : (X.card - U.card)*d^3 + U.card*d^3 = X.card*d^3 := by
    rw [← Nat.add_mul,ht]
  nlinarith only [main,hs]

/-- Row classes U and A, independent A and B, and clipped column excess. -/
theorem one_side (tri : G.Triangle a b c)
    {B U A : Finset V} (ind : G.Independent B) (sub : B ⊆ G.Y b a c)
    (su : U ⊆ G.Y a b c) (ha : A ⊆ U) (ia : G.Independent A) :
    (2 * U.card - (G.X a b c).card) * (2 * B.card - (G.X b a c).card)
      + 2 * G.miss A B ≤ 4 * G.miss U B := by
  let d := 2 * B.card - (G.X b a c).card
  have h := G.weighted_rank tri ind sub (d:=d) rfl su (L:=d*d)
    (G.pay d A B) (G.receive d U A B) (fun r _ => G.pay_le d A B r)
    (fun r _ => G.receive_le d U A B r) (by
      intro r hr w _ e
      exact G.fit d U A B ia e (fun hw => G.defect_pair tri (su hr) (su hw) e ind sub))
  have hu : U ⊆ G.X a b c := su.trans (filter_subset _ _)
  have sp := G.miss_split ha B
  have cnt := G.counted d ha B hu h
  change _ * d + _ ≤ _
  rw [Nat.sub_mul]
  rcases cnt with h' | hz
  · omega
  rw [hz,mul_zero,mul_zero]
  omega

end Erdos917.Critical

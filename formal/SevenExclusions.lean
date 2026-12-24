module

public import SevenWords
public import FourBan

/-! Lift the two labelled counts of Corollary 7 to words of length seven.
All relabellings are allowed. Overcounting an excluded word is harmless. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical
variable {V : Type} [Fintype V] (G : Critical V)

@[expose] def bannedAtStart (u : Word V) : Prop :=
  ((splitFour u).1, (splitFour u).2.1) ∈ G.fives ∨ splitFour u ∈ G.joins

@[expose] def excluded (u : Word V) : Prop :=
  ¬ Function.Injective u ∨ ∃ σ : Order7, G.bannedAtStart (reorder σ u)

/-- One error scale for the four-root, collision and forbidden-graph terms. -/
@[expose] def samplingError (b : ℕ) : ℝ :=
  ((b : ℝ) + 1) * (Fintype.card V : ℝ)^6 +
    ((G.exceptional b).card : ℝ) * (Fintype.card V : ℝ)^3

theorem error_nonneg (b : ℕ) : 0 ≤ G.samplingError b := by
  unfold samplingError
  positivity

theorem first_five_total :
    (∑ u : Word V, hit (((splitFour u).1, (splitFour u).2.1) ∈ G.fives)) =
      (G.fives.card : ℝ) * (Fintype.card V : ℝ)^2 := by
  let e : Word V ≃ ((Idx → V) × V) × V × V :=
    splitFour.trans (Equiv.prodAssoc _ _ _).symm
  rw [show (∑ u : Word V, hit (((splitFour u).1, (splitFour u).2.1) ∈ G.fives)) =
      ∑ t : ((Idx → V) × V) × V × V, hit (t.1 ∈ G.fives) from
        Fintype.sum_equiv e _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type, ← hit_card G.fives, sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul]
  ring

theorem banned_total :
    (∑ u, hit (G.bannedAtStart u)) ≤ (G.fives.card : ℝ) * (Fintype.card V : ℝ)^2 +
      (G.joins.card : ℝ) := by
  have hj : (∑ u : Word V, hit (splitFour u ∈ G.joins)) = (G.joins.card : ℝ) :=
    ((splitFour (V := V)).sum_comp (fun t => hit (t ∈ G.joins))).trans (hit_card _)
  rw [← hj, ← G.first_five_total, ← sum_add_distrib]
  exact sum_le_sum (fun _ _ => hit_or _ _)

theorem excluded_total :
    (∑ u, hit (G.excluded u)) ≤ 21 * (Fintype.card V : ℝ)^6 +
      5040 * ((G.fives.card : ℝ) * (Fintype.card V : ℝ)^2 + (G.joins.card : ℝ)) := by
  calc
    _ ≤ ∑ u : Word V, (hit (¬Function.Injective u) +
        ∑ σ : Order7, hit (G.bannedAtStart (reorder σ u))) := by
      apply sum_le_sum
      intro u _
      exact (hit_or _ _).trans (add_le_add le_rfl (hit_exists _))
    _ ≤ _ := by
      rw [sum_add_distrib]
      apply add_le_add (collision_bound (V := V))
      rw [sum_comm]
      calc
        _ = ∑ _σ : Order7, ∑ u : Word V, hit (G.bannedAtStart u) := by
          apply sum_congr rfl
          intro σ _
          exact (reorder σ).sum_comp (fun u => hit (G.bannedAtStart u))
        _ ≤ _ := by
          rw [sum_const,card_univ,order_card,nsmul_eq_mul]
          push_cast
          exact mul_le_mul_of_nonneg_left G.banned_total (by norm_num)

theorem excluded_error (b : ℕ) :
    (∑ u, hit (G.excluded u)) ≤ 20160 * G.samplingError b := by
  let n : ℝ := Fintype.card V
  let E : ℝ := (G.exceptional b).card
  have f : (G.fives.card : ℝ) ≤ E * n + b * n^4 := by
    unfold E n
    exact_mod_cast G.five_count b
  have j : (G.joins.card : ℝ) ≤ E * n^3 + 3 * b * n^6 := by
    unfold E n
    exact_mod_cast G.join_count b
  have en : 0 ≤ E * n^3 := by unfold E n; positivity
  apply G.excluded_total.trans
  change 21 * n^6 + 5040 * ((G.fives.card : ℝ) * n^2 + G.joins.card) ≤
    20160 * (((b : ℝ) + 1) * n^6 + E * n^3)
  linarith only [mul_le_mul_of_nonneg_right f (sq_nonneg n), j, en,
    show 0 ≤ n^6 by positivity]

end Erdos917.Critical

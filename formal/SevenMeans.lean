module

public import SevenDistinct

/-! The two little-o statements for the injective sample of Section 5.
The same threshold works for every graph of the given order. -/

public section
noncomputable section
open Finset Filter
open scoped Classical
namespace Erdos917.Critical
variable {V : Type} [Fintype V]

theorem count_partition :
    orderedCount V + (∑ u : Word V, hit (¬ Function.Injective u)) =
      (Fintype.card V : ℝ)^7 := by
  unfold orderedCount
  rw [← sum_add_distrib]
  simp only [hit_complement,sum_const,card_univ,word_card,nsmul_eq_mul,Nat.cast_pow,mul_one]

theorem count_lower {n : ℕ} (hn : 42 ≤ n) : (n : ℝ)^7 ≤ 2 * orderedCount (Fin n) := by
  have p := count_partition (V := Fin n)
  have c := collision_bound (V := Fin n)
  rw [Fintype.card_fin] at p c
  have h : (42 : ℝ) ≤ n := by exact_mod_cast hn
  linarith only [p,c,mul_le_mul_of_nonneg_right h (show 0 ≤ (n : ℝ)^6 by positivity)]

theorem ordered_loss (f : Word V → ℝ) {M : ℝ} (hm : 0 ≤ M) (h : ∀ u, f u ≤ M) :
    (∑ u, f u) ≤ orderedSum f + M * (21 * (Fintype.card V : ℝ)^6) := by
  calc
    _ ≤ orderedSum f + M * ∑ u : Word V, hit (¬ Function.Injective u) := by
      unfold orderedSum
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro u _
      by_cases good : Function.Injective u
      · simp [hit,good]
      · simpa [hit,good] using h u
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left collision_bound hm)

theorem ordered_orbit (f : Word V → ℝ) :
    orderedSum (orbitScore f) = orderedSum f / (2 * 100000000000000) := by
  have h (σ : Order7) :
      ∑ u : Word V, hit (Function.Injective u) * f (reorder σ u) = orderedSum f := by
    unfold orderedSum
    apply Fintype.sum_equiv (reorder σ)
    intro u
    have e : Function.Injective (reorder σ u) ↔ Function.Injective u := by
      constructor
      · intro hi i j he
        have eq : σ.symm i = σ.symm j := hi (by simp [reorder_apply,he])
        exact σ.symm.injective eq
      · exact fun hi => hi.comp σ.injective
    rw [e]
  unfold orderedSum orbitScore
  simp only [← mul_div_assoc, mul_sum, ← sum_div]
  rw [sum_comm]
  simp_rw [h]
  rw [sum_const,card_univ,order_card,nsmul_eq_mul]
  unfold orderedSum
  push_cast
  ring

variable (G : Critical V)

theorem ordered_excluded (b : ℕ) :
    orderedSum (fun u => hit (G.excluded u)) ≤ 20160 * G.samplingError b := by
  apply le_trans _ (G.excluded_error b)
  exact sum_le_sum (fun _ _ => mul_le_of_le_one_left (hit_nonneg _) (hit_le_one _))

theorem ordered_test {A : Word V → ℝ} {M c : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ c)
    (bound : ∀ u, A u ≤ M) (test : G.FiniteTest A c) :
    orderedSum G.edgeTerm + orderedSum A / (2 * 100000000000000) ≤
      c * orderedCount V + (1+M) * orderedSum (fun u => hit (G.excluded u)) := by
  rw [← ordered_orbit]
  unfold orderedSum orderedCount
  rw [← sum_add_distrib,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro u _
  linarith only [mul_le_mul_of_nonneg_left (G.pointwise_test hm hc bound test u)
    (hit_nonneg (Function.Injective u))]

/-- Passing to the distinct-vertex distribution costs at most 21 M n^6 in total. -/
theorem ordered_total (blocks : Blocks) (B : Row.B.Sound) (C : Row.C.Sound)
    (tables : ∀ i, (blocks i).PSD) (b : ℕ) {M : ℝ} (hm : 0 ≤ M)
    (bounded : ∀ u, G.evaluate (fullScore blocks) u ≤ M) :
    -((2784602576897145264 + 21 * M) * G.samplingError b) ≤
      orderedSum (G.evaluate (fullScore blocks)) := by
  have err : (Fintype.card V : ℝ)^6 ≤ G.samplingError b := by
    unfold samplingError
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact le_mul_of_one_le_left (by positivity) (by simp)
  linarith only [G.full_total blocks B C tables b,
    ordered_loss _ hm bounded, mul_le_mul_of_nonneg_left err hm]

/-- For distinct samples, the expected score is at least -ε and the
probability of an excluded graph is at most ε, uniformly for large n. -/
theorem ordered_limits (B : Row.B.Sound) (C : Row.C.Sound)
    (tables : ∀ i, (dataRaw i).HasLDL) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Critical (Fin n),
      -ε ≤ orderedMean (G.evaluate (fullScore dataBlocks)) ∧
      orderedMean (fun u => hit (G.excluded u)) ≤ ε := by
  obtain ⟨M,hm,hM⟩ := bounded_score (fullScore dataBlocks)
  let R : ℝ := 2784602576897145264 + 21 * M
  have hr : 20160 ≤ R := by unfold R; linarith
  have pos : 0 < R := by linarith
  let δ := ε / (2 * R)
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [error_small typical δ hd, eventually_ge_atTop 42] with n hn hn42
  intro G
  have hp := count_positive (show 7 ≤ n by omega)
  obtain ⟨b,hb⟩ := hn G
  have h : R * G.samplingError b ≤ ε * orderedCount (Fin n) := by
    have hc := mul_le_mul_of_nonneg_left (count_lower hn42) hd.le
    have eq : δ * (2 * R) = ε := div_mul_cancel₀ _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left (hb.trans hc) pos.le,
      congrArg (fun x => x * orderedCount (Fin n)) eq]
  constructor
  · apply (le_div_iff₀ hp).mpr
    have lower : -(R * G.samplingError b) ≤ orderedSum (G.evaluate (fullScore dataBlocks)) :=
      G.ordered_total dataBlocks B C (data_psd tables) b hm (fun _ => hM _ _)
    linarith only [lower,h]
  · apply (div_le_iff₀ hp).mpr
    exact (G.ordered_excluded b).trans
      ((mul_le_mul_of_nonneg_right hr (G.error_nonneg b)).trans h)

/-- The last inequality of Section 5 with its original n(n-1) denominator. -/
theorem paper_ordered (B : Row.B.Sound) (C : Row.C.Sound)
    (tables : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 153 500)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Critical (Fin n),
      (G.edgeCount : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 153 / 500 + ε := by
  obtain ⟨M,hm,hM⟩ := bounded_score (fullScore dataBlocks)
  let δ := ε / (2 + M)
  have hd : 0 < δ := by unfold δ; positivity
  have ok := data_test (by decide) test
  push_cast at ok
  filter_upwards [ordered_limits B C tables δ hd, eventually_ge_atTop 7] with n hn hn7
  intro G
  have hp := count_positive hn7
  obtain ⟨lo,hi⟩ := hn G
  have weight := G.ordered_test (A := G.evaluate (fullScore dataBlocks)) hm
    (by norm_num) (fun _ => hM _ _) (G.pattern_test ok)
  rw [← G.distinct_edges hn7]
  apply (div_le_iff₀ hp).mpr
  have eq : δ * (2 + M) = ε := div_mul_cancel₀ _ (by positivity)
  have top := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp hi)
    (show 0 ≤ 1 + M by positivity)
  linarith only [weight,(le_div_iff₀ hp).mp lo,top,
    congrArg (fun x => x * orderedCount (Fin n)) eq,mul_pos hd hp]

end Erdos917.Critical

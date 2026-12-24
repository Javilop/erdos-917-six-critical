module

public import SevenExclusions

/-! Average the seven-vertex inequality (9) exactly. No independence or
exchangeability assumptions on a distribution are required. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical
variable {V : Type}

/-- The integer scale is D = 10^14. -/
@[expose] def orbitScore (A : Word V → ℝ) (u : Word V) : ℝ :=
  (∑ σ : Order7, A (reorder σ u)) / (2 * 100000000000000 * 5040)

theorem orbit_upper (A : Word V → ℝ) {M : ℝ} (hm : 0 ≤ M) (h : ∀ u, A u ≤ M)
    (u : Word V) : orbitScore A u ≤ M := by
  have t : (∑ σ : Order7, A (reorder σ u)) ≤ ∑ _σ : Order7, M :=
    sum_le_sum (fun _ _ => h _)
  rw [sum_const,card_univ,order_card,nsmul_eq_mul] at t
  push_cast at t
  unfold orbitScore
  linarith

variable [Fintype V]

theorem orbit_total (A : Word V → ℝ) :
    ∑ u, orbitScore A u = (∑ u, A u) / (2 * 100000000000000) := by
  unfold orbitScore
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  have h (σ : Order7) : ∑ u, A (reorder σ u) = ∑ u, A u := (reorder σ).sum_comp A
  simp_rw [h]
  rw [sum_const,card_univ,order_card,nsmul_eq_mul]
  push_cast
  ring

variable (G : Critical V)

/-- The finite premise. On an injective word not excluded by the two graph tests,
the edge score plus the certificate averaged over all 5040 orders is at most c. -/
@[expose] def FiniteTest (A : Word V → ℝ) (c : ℝ) : Prop :=
  ∀ u : Word V, ¬ G.excluded u → G.edgeTerm u + orbitScore A u ≤ c

theorem pointwise_test {A : Word V → ℝ} {M c : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ c)
    (bound : ∀ u, A u ≤ M) (test : G.FiniteTest A c) (u : Word V) :
    G.edgeTerm u + orbitScore A u ≤ c + (1 + M) * hit (G.excluded u) := by
  by_cases h : G.excluded u
  · have a := G.edgeTerm_upper u
    have d := orbit_upper A hm bound u
    rw [hit, ite_eq_left h]
    linarith
  · rw [hit, ite_eq_right h, mul_zero, add_zero]
    exact test u h

variable [LinearOrder V]

theorem averaged_test {A : Word V → ℝ} {M c : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ c)
    (bound : ∀ u, A u ≤ M) (test : G.FiniteTest A c) :
    (G.edgeCount : ℝ) * (Fintype.card V : ℝ)^5 + (∑ u, A u) / (2 * 100000000000000)
      ≤ c * (Fintype.card V : ℝ)^7 + (1+M) * ∑ u, hit (G.excluded u) := by
  have h := sum_le_sum (s := univ) (fun u _ => G.pointwise_test hm hc bound test u)
  rw [sum_add_distrib, sum_add_distrib, G.total_edges, orbit_total, sum_const,
    card_univ,word_card,nsmul_eq_mul,← mul_sum] at h
  push_cast at h
  rwa [mul_comm c]

/-- A finite inequality at each order n and each cutoff b. -/
@[expose] def Effective (c R : ℝ) : Prop :=
  ∀ b : ℕ, (G.edgeCount : ℝ) * (Fintype.card V : ℝ)^5 ≤
    c * (Fintype.card V : ℝ)^7 + R * G.samplingError b

theorem finite_to_effective {A : Word V → ℝ} {M c C : ℝ} (hm : 0 ≤ M) (hc : 0 ≤ c)
    (bound : ∀ u, A u ≤ M) (test : G.FiniteTest A c)
    (budget : ∀ b, -(C * G.samplingError b) ≤ ∑ u, A u) :
    G.Effective c (20160 * (1 + M) + C / (2 * 100000000000000)) := by
  intro b
  have e := mul_le_mul_of_nonneg_left (G.excluded_error b) (show 0 ≤ 1 + M by linarith)
  linarith only [G.averaged_test hm hc bound test, e, budget b]

end Erdos917.Critical

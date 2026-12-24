module

public import SevenAverage
public import FourSparse
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Order.Lattice.Nat

/-! The two quantifiers in Section 5. First choose η and only then choose n.
The order-dependent graph need not exist at all values of n. -/

public section
noncomputable section
open Finset Filter
open scoped Classical
namespace Erdos917.Critical

/-- Attainable edge counts for labelled graphs of order n, allowing isolated vertices. -/
@[expose] def attainable (n : ℕ) : Set ℕ :=
  {m | ∃ G : Critical (Fin n), G.edgeCount = m}

/-- The empty supremum in the naturals is zero. -/
@[expose] def f6 (n : ℕ) : ℕ := sSup (attainable n)

theorem attainable_bounded (n : ℕ) : BddAbove (attainable n) := by
  refine ⟨n^2, ?_⟩
  rintro _ ⟨G, rfl⟩
  simpa only [Fintype.card_fin] using G.edgeCount_bound

theorem attained_or_zero (n : ℕ) :
    (∃ G : Critical (Fin n), G.edgeCount = f6 n) ∨ f6 n = 0 := by
  by_cases h : (attainable n).Nonempty
  · exact .inl (Nat.sSup_mem h (attainable_bounded n))
  · right
    rw [f6, Set.not_nonempty_iff_eq_empty.mp h, csSup_empty]
    rfl

theorem edge_le_f6 {n : ℕ} (G : Critical (Fin n)) : G.edgeCount ≤ f6 n :=
  le_csSup (attainable_bounded n) (show G.edgeCount ∈ attainable n from ⟨G,rfl⟩)

/-- The single threshold works simultaneously for every graph of the given order.
There is no uniformity requirement on the threshold in the typicality hypothesis. -/
theorem error_small (typ : Typical) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Critical (Fin n), ∃ b : ℕ,
      G.samplingError b ≤ δ * (n : ℝ)^7 := by
  obtain ⟨D,hD,typical⟩ := typ
  let η := min (1/2 : ℝ) (δ / (2 * (D + 4)))
  have den : 0 < 2 * (D + 4) := by linarith
  have pos : 0 < η := lt_min (by norm_num) (div_pos hd den)
  have small : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have prod : η * (2 * (D + 4)) ≤ δ := (le_div_iff₀ den).mp (min_le_right _ _)
  obtain ⟨N,hn⟩ := typical η pos small
  obtain ⟨M,hm⟩ := exists_nat_gt (10 / δ)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M] with n hnN hnM
  intro G
  obtain ⟨b,hb,exc⟩ := hn n hnN G
  have large := (div_lt_iff₀ hd).mp (hm.trans_le (show (M : ℝ) ≤ n by exact_mod_cast hnM))
  have combined : (b : ℝ) + 1 + D * η * n ≤ δ * n := by
    linarith only [hb,large,mul_le_mul_of_nonneg_right prod (Nat.cast_nonneg n)]
  refine ⟨b, ?_⟩
  rw [samplingError,Fintype.card_fin]
  linarith only [mul_le_mul_of_nonneg_right exc (show 0 ≤ (n : ℝ)^3 by positivity),
    mul_le_mul_of_nonneg_right combined (show 0 ≤ (n : ℝ)^6 by positivity)]

/-- An effective unnormalised bound implies an eventual bound for every graph. -/
theorem eventual_edges {c R : ℝ} (typ : Typical) (hR : 0 ≤ R)
    (bound : ∀ n : ℕ, ∀ G : Critical (Fin n), G.Effective c R)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ G : Critical (Fin n),
      (G.edgeCount : ℝ) ≤ (c + ε) * (n : ℝ)^2 := by
  let δ := ε / (R + 1)
  have pos : 0 < R + 1 := by linarith
  have hd : 0 < δ := div_pos he pos
  have slack : R * δ ≤ ε := by
    have equality : δ * (R + 1) = ε := div_mul_cancel₀ _ pos.ne'
    linarith
  filter_upwards [error_small typ δ hd, eventually_gt_atTop 0] with n hn hn0
  intro G
  obtain ⟨b,hb⟩ := hn G
  have ef := bound n G b
  rw [Fintype.card_fin] at ef
  have np : 0 < (n : ℝ) := by exact_mod_cast hn0
  apply le_of_mul_le_mul_right _ (show 0 < (n : ℝ)^5 by positivity)
  linarith only [ef, mul_le_mul_of_nonneg_left hb hR,
    mul_le_mul_of_nonneg_right slack (show 0 ≤ (n : ℝ)^7 by positivity)]

theorem eventual_f6 {c R : ℝ} (typ : Typical) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (bound : ∀ n : ℕ, ∀ G : Critical (Fin n), G.Effective c R)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (f6 n : ℝ) / (n : ℝ)^2 ≤ c + ε := by
  filter_upwards [eventual_edges typ hR bound ε he, eventually_gt_atTop 0] with n hn hn0
  have np : 0 < (n : ℝ) := by exact_mod_cast hn0
  apply (div_le_iff₀ (show 0 < (n : ℝ)^2 by positivity)).mpr
  rcases attained_or_zero n with ⟨G,hG⟩|h
  · rw [← hG]
    exact hn G
  · rw [h, Nat.cast_zero]
    positivity

/-- Real limsup, with the zero convention at orders with no such graph. -/
theorem effective_limsup {c R : ℝ} (typ : Typical) (hc : 0 ≤ c) (hR : 0 ≤ R)
    (bound : ∀ n : ℕ, ∀ G : Critical (Fin n), G.Effective c R) :
    limsup (fun n : ℕ => (f6 n : ℝ) / (n : ℝ)^2) atTop ≤ c := by
  apply le_of_forall_pos_le_add
  intro ε he
  exact limsup_le_of_le
    (isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) (fun _ => by positivity))
    (eventual_f6 typ hc hR bound ε he)

end Erdos917.Critical

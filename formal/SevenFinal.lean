module

public import SevenBlocks
public import SevenFour
public import SevenTriangle
public import SevenLimit

/-! Section 5 with the exact five weights of Lemma 9 and all 57 blocks. -/

public section
noncomputable section
open Finset Filter
open scoped Classical
namespace Erdos917.Critical

abbrev Blocks := Fin 57 → SevenBlock

/-- All five weights and the unweighted sum of the 57 quadratic blocks. -/
@[expose] def fullScore (blocks : Blocks) (p q : Pattern 7) : ℝ :=
  5565227298197 * fourScore .B 1 p +
  2696474176165 * fourScore .B 3 p +
  98632158560 * fourScore .C 1 p +
  723288646160 * fourScore .C 2 p +
  19684234910358 * triangleScore p q +
  ∑ i, (blocks i).value p

/-- The uniform loss is the sum of the first four weights times 306552. -/
theorem full_total {V : Type} [Fintype V] (G : Critical V) (blocks : Blocks)
    (B : Row.B.Sound) (C : Row.C.Sound) (psd : ∀ i, (blocks i).PSD) (b : ℕ) :
    -(2784602576897145264 * G.samplingError b) ≤
      ∑ u, G.evaluate (fullScore blocks) u := by
  have t := G.triangle_total
  unfold evaluate at t
  unfold evaluate fullScore
  simp only [sum_add_distrib, ← mul_sum]
  linarith only [G.four_total .B 1 B b, G.four_total .B 3 B b, G.four_total .C 1 C b,
    G.four_total .C 2 C b, t, G.all_blocks blocks psd]

theorem uniform_certificate {c : ℝ} (hc : 0 ≤ c) (blocks : Blocks)
    (B : Row.B.Sound) (C : Row.C.Sound) (psd : ∀ i, (blocks i).PSD)
    (test : VerifiedOnSeven (fullScore blocks) c) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, ∀ G : Critical (Fin n), G.Effective c R := by
  obtain ⟨M,hm,hM⟩ := bounded_score (fullScore blocks)
  refine ⟨20160 * (1 + M) + 2784602576897145264 / (2 * 100000000000000),
    by positivity, ?_⟩
  intro n G
  exact G.finite_to_effective hm hc (fun _ => hM _ _) (G.pattern_test test)
    (G.full_total blocks B C psd)

/-- No asymptotic premise other than the uniform version of Lemma 5.
The other inputs are the two finite sign tests, block positivity and (9). -/
theorem certificate_limsup {c : ℝ} (hc : 0 ≤ c) (blocks : Blocks) (typ : Typical)
    (B : Row.B.Sound) (C : Row.C.Sound) (psd : ∀ i, (blocks i).PSD)
    (test : VerifiedOnSeven (fullScore blocks) c) :
    limsup (fun n : ℕ => (f6 n : ℝ) / (n : ℝ)^2) atTop ≤ c := by
  obtain ⟨R,hR,bound⟩ := uniform_certificate hc blocks B C psd test
  exact effective_limsup typ hc hR bound

/-- Theorem 1 from the premises as printed. -/
theorem section_five (blocks : Blocks) (typ : Typical) (B : Row.B.Sound) (C : Row.C.Sound)
    (psd : ∀ i, (blocks i).PSD) (test : VerifiedOnSeven (fullScore blocks) (153 / 500)) :
    limsup (fun n : ℕ => (f6 n : ℝ) / (n : ℝ)^2) atTop ≤ 153 / 500 :=
  certificate_limsup (by norm_num) blocks typ B C psd test

/-- The smaller maximum reported by both integer verifiers passes unchanged
through averaging. The positive slack yields a strict improvement eventually. -/
theorem exact_maximum (blocks : Blocks) (typ : Typical) (B : Row.B.Sound) (C : Row.C.Sound)
    (psd : ∀ i, (blocks i).PSD)
    (test : VerifiedOnSeven (fullScore blocks) (478081446189 / 1562500000000)) :
    limsup (fun n : ℕ => (f6 n : ℝ) / (n : ℝ)^2) atTop ≤ 478081446189 / 1562500000000 ∧
    ∀ᶠ n : ℕ in atTop, 500 * f6 n < 153 * n^2 := by
  obtain ⟨R,hR,bound⟩ := uniform_certificate (by norm_num) blocks B C psd test
  refine ⟨effective_limsup typ (by norm_num) hR bound, ?_⟩
  have he := eventual_f6 typ (by norm_num) hR bound (43553811 / 3125000000000) (by norm_num)
  filter_upwards [he, eventually_gt_atTop 0] with n hn hn0
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn0
  have h : (f6 n : ℝ) / (n : ℝ)^2 < 153 / 500 := hn.trans_lt (by norm_num)
  have ht := (div_lt_iff₀ (show 0 < (n : ℝ)^2 by positivity)).mp h
  have final : (500 : ℝ) * f6 n < 153 * (n : ℝ)^2 := by linarith only [ht]
  exact_mod_cast final

end Erdos917.Critical

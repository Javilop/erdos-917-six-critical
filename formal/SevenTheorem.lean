module

public import SevenInput
public import SevenLDL
public import FourTypical

/-! Theorem 1 for the data generated from checks/proof.json.
Every premise is one of the finite certificate checks. In particular there
is no graph-theoretic, sampling, uniformity or limiting hypothesis. -/

public section
noncomputable section
open Filter
namespace Erdos917.Critical

theorem data_psd (factors : ∀ i, (dataRaw i).HasLDL) :
    ∀ i, (dataBlocks i).PSD :=
  fun i => (dataRaw i).psd_of_ldl (factors i)

theorem data_test {a b : ℤ} (hb : 0 < b) (test : IntegerCheck dataRaw a b) :
    VerifiedOnSeven (fullScore dataBlocks) ((a : ℝ) / (b : ℝ)) :=
  integer_to_seven hb test

/-- The uniform estimate before taking the limit, from the printed threshold. -/
theorem paper_effective (B : Row.B.Sound) (C : Row.C.Sound)
    (factors : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 153 500) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ n : ℕ, ∀ G : Critical (Fin n), ∀ b : ℕ,
      (G.edgeCount : ℝ) * (n : ℝ)^5 ≤ (153 / 500) * (n : ℝ)^7 +
        R * (((b : ℝ) + 1) * (n : ℝ)^6 + ((G.exceptional b).card : ℝ) * (n : ℝ)^3) := by
  have t := data_test (by decide) test
  push_cast at t
  obtain ⟨R,hR,bound⟩ := uniform_certificate (by norm_num) dataBlocks B C (data_psd factors) t
  refine ⟨R,hR,?_⟩
  intro n G b
  simpa only [samplingError,Fintype.card_fin] using bound n G b

/-- The target in Section 5 with the exact constants from the printed inequality. -/
theorem paper_limsup (B : Row.B.Sound) (C : Row.C.Sound)
    (factors : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 153 500) :
    limsup (fun n : ℕ => (f6 n : ℝ) / (n : ℝ)^2) atTop ≤ 153 / 500 := by
  have t := data_test (by decide) test
  push_cast at t
  exact section_five dataBlocks typical B C (data_psd factors) t

/-- The exact maximum in the two finite verifiers yields the sharper limsup
and hence the strict integer bound at every sufficiently large order. -/
theorem data_maximum (B : Row.B.Sound) (C : Row.C.Sound)
    (factors : ∀ i, (dataRaw i).HasLDL)
    (test : IntegerCheck dataRaw 478081446189 1562500000000) :
    limsup (fun n : ℕ => (f6 n : ℝ) / (n : ℝ)^2) atTop ≤ 478081446189 / 1562500000000 ∧
    ∀ᶠ n : ℕ in atTop, 500 * f6 n < 153 * n^2 := by
  have t := data_test (by decide) test
  push_cast at t
  exact exact_maximum dataBlocks typical B C (data_psd factors) t

end Erdos917.Critical

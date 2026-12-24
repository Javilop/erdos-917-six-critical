module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section
noncomputable section
open Finset Module
open scoped Classical
namespace Erdos917.Bridge

/- A two-sided nullspace proof of the witness rectangle bound of
Cinna Davis. We use rational differences on a two-coloured rectangle.
No tensor-product or graph library is required. -/

variable {U V A B : Type} [Fintype U] [Fintype V] [Fintype A] [Fintype B]
variable (P : A → Finset U) (Q : B → Finset V)

@[expose] def tests (M : Type) [AddCommGroup M] [Module ℚ M] :
    (U → M) →ₗ[ℚ] (A → M) where
  toFun f a := ∑ x ∈ P a, f x
  map_add' f g := by ext a; simp [sum_add_distrib]
  map_smul' c f := by ext a; simp [Finset.smul_sum]

omit [Fintype V] [Fintype B] in
theorem lower (M : Type) [AddCommGroup M] [Module ℚ M] [Module.Finite ℚ M] :
    (Fintype.card U - Fintype.card A) * finrank ℚ M ≤
      finrank ℚ ↥(tests P M).ker := by
  have h := (tests P M).finrank_range_add_finrank_ker
  have h' := (tests P M).range.finrank_le
  rw [Module.finrank_pi_fintype] at h h'
  simp only [Finset.sum_const, card_univ, smul_eq_mul] at h h'
  rw [Nat.sub_mul]
  omega

abbrev Rows := ↥(tests Q ℚ).ker
abbrev Space := ↥(tests P (Rows Q)).ker

@[expose] def eval (f : Space P Q) (x : U) (y : V) : ℚ := (f.val x).val y

omit [Fintype U] [Fintype V] [Fintype A] [Fintype B] in
theorem rows_zero (f : Space P Q) (x : U) (b : B) :
    ∑ y ∈ Q b, eval P Q f x y = 0 := by
  exact congrFun (LinearMap.mem_ker.mp (f.val x).property) b

omit [Fintype U] [Fintype V] [Fintype A] [Fintype B] in
theorem cols_zero (f : Space P Q) (a : A) (y : V) :
    ∑ x ∈ P a, eval P Q f x y = 0 := by
  have h : ∑ x ∈ P a, f.val x = 0 :=
    congrFun (LinearMap.mem_ker.mp f.property) a
  have h' := congrArg (fun z : Rows Q => z.val y) h
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_zero, Pi.zero_apply,
    eval] using h'

theorem size_lower :
    (Fintype.card U - Fintype.card A) * (Fintype.card V - Fintype.card B)
      ≤ finrank ℚ (Space P Q) := by
  apply le_trans _ (lower P (Rows Q))
  apply Nat.mul_le_mul_left
  simpa only [Module.finrank_self, Nat.mul_one] using (lower Q ℚ)

variable (E : U → V → Prop)

/-- Each edge can be separated by a difference of two functions
on some witness rectangle containing the edge. -/
@[expose] def Separates : Prop :=
  ∀ x y, E x y → ∃ a b, ∃ (r : U → ℚ) (s : V → ℚ),
    x ∈ P a ∧ y ∈ Q b ∧ r x - s y = 1 ∧
    ∀ i ∈ P a, ∀ j ∈ Q b, E i j → (i ≠ x ∨ j ≠ y) → r i = s j

abbrev Missing := {p : U × V // ¬ E p.1 p.2}

@[expose] def restrictMissing : Space P Q →ₗ[ℚ] (Missing E → ℚ) where
  toFun f v := eval P Q f v.val.1 v.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype U] [Fintype V] [Fintype A] [Fintype B] in
theorem test_zero (f : Space P Q) (a : A) (b : B) (r : U → ℚ) (s : V → ℚ) :
    ∑ i ∈ P a, ∑ j ∈ Q b, (r i - s j) * eval P Q f i j = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib]
  conv_lhs =>
    rhs
    rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, rows_zero, cols_zero, mul_zero, Finset.sum_const_zero, sub_zero]

omit [Fintype U] [Fintype V] [Fintype A] [Fintype B] in
theorem restriction_injective (h : Separates P Q E) :
    Function.Injective (restrictMissing P Q E) := by
  intro f₁ f₂ eq
  apply sub_eq_zero.mp
  let f : Space P Q := f₁ - f₂
  have hf : restrictMissing P Q E f = 0 := by
    funext p
    exact sub_eq_zero.mpr (congrFun eq p)
  change f = 0
  have missing : ∀ i j, ¬ E i j → eval P Q f i j = 0 := by
    intro i j hij
    exact congrFun hf ⟨(i,j),hij⟩
  apply Subtype.ext
  funext x
  apply Subtype.ext
  funext y
  change eval P Q f x y = 0
  by_cases he : E x y
  · obtain ⟨a,b,r,s,hx,hy,hxy,rest⟩ := h x y he
    have hz := test_zero P Q f a b r s
    have oth : ∀ i ∈ P a, ∀ j ∈ Q b, (i ≠ x ∨ j ≠ y) →
        (r i - s j) * eval P Q f i j = 0 := by
      intro i hi j hj hne
      by_cases e : E i j
      · rw [rest i hi j hj e hne, sub_self, zero_mul]
      · rw [missing i j e, mul_zero]
    rw [Finset.sum_eq_single_of_mem x hx] at hz
    · rw [Finset.sum_eq_single_of_mem y hy] at hz
      · simpa only [hxy, one_mul] using hz
      · exact fun j hj hjy => oth x hx j hj (Or.inr hjy)
    · intro i hi hix
      exact Finset.sum_eq_zero fun j hj => oth i hi j hj (Or.inl hix)
  · exact missing x y he

/-- Witness count with no assumptions about independence among
the rows of the two incidence matrices. -/
theorem rank_bound (h : Separates P Q E) :
    (Fintype.card U - Fintype.card A) * (Fintype.card V - Fintype.card B)
      ≤ Fintype.card (Missing E) := by
  apply le_trans (size_lower P Q)
  simpa only [Module.finrank_pi] using
    (LinearMap.finrank_le_finrank_of_injective (restriction_injective P Q E h))

end Erdos917.Bridge

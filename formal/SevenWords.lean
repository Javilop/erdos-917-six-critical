module

public import Critical
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity

/-! Section 5 with replacement. All seven entries range independently over V.
Twenty-one pair events account for all coincidences. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

abbrev Word (V : Type) := Fin 7 → V
abbrev Order7 := Equiv.Perm (Fin 7)
abbrev Pair7 := {p : Fin 7 × Fin 7 // p.1 < p.2}

theorem order_card : Fintype.card Order7 = 5040 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  rfl

theorem pair_card : Fintype.card Pair7 = 21 := by decide

@[expose] def hit (p : Prop) : ℝ := if p then 1 else 0

theorem hit_eq (p : Prop) [Decidable p] : hit p = if p then 1 else 0 := by
  by_cases h : p <;> simp [hit,h]

theorem hit_nonneg (p : Prop) : 0 ≤ hit p := by unfold hit; split <;> simp
theorem hit_le_one (p : Prop) : hit p ≤ 1 := by unfold hit; split <;> simp

theorem hit_card {α : Type} [Fintype α] (s : Finset α) :
    ∑ i : α, hit (i ∈ s) = (s.card : ℝ) := by
  simp_rw [hit_eq]
  simp

theorem hit_exists {α : Type} [Fintype α] (p : α → Prop) :
    hit (∃ i, p i) ≤ ∑ i, hit (p i) := by
  by_cases h : ∃ i, p i
  · obtain ⟨i, hi⟩ := h
    apply (hit_le_one _).trans
    have hh : hit (p i) = 1 := by simp [hit, hi]
    rw [← hh]
    exact single_le_sum (f := fun j => hit (p j)) (fun _ _ => hit_nonneg _) (mem_univ i)
  · rw [hit, ite_eq_right h]
    exact sum_nonneg (fun _ _ => hit_nonneg _)

theorem hit_or (p q : Prop) : hit (p ∨ q) ≤ hit p + hit q := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hit, hp, hq]

variable {V : Type}

/-- Simultaneous reordering of the seven positions. -/
@[expose] def reorder (σ : Order7) : Word V ≃ Word V :=
  Equiv.arrowCongr σ.symm (Equiv.refl V)

theorem reorder_apply (σ : Order7) (u : Word V) (i : Fin 7) :
    reorder σ u i = u (σ i) := rfl

theorem move_two (i j : Fin 7) (hne : i ≠ j) : ∃ σ : Order7, σ 0 = i ∧ σ 1 = j := by
  let σ : Order7 := Equiv.swap 0 i
  have h0 : σ 0 = i := Equiv.swap_apply_left _ _
  have hn : (0 : Fin 7) ≠ σ.symm j := by
    intro he
    exact hne (h0.symm.trans ((congrArg σ he).trans (σ.apply_symm_apply j)))
  refine ⟨(Equiv.swap 1 (σ.symm j)).trans σ, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne (by decide) hn, h0]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

@[expose] def splitTwo : Word V ≃ V × V × (Fin 5 → V) :=
  (Fin.consEquiv (n := 6) (fun _ => V)).symm.trans
    ((Equiv.refl V).prodCongr (Fin.consEquiv (n := 5) (fun _ => V)).symm)

@[expose] def splitFour : Word V ≃ (Fin 4 → V) × V × V × V where
  toFun u := (![u 0,u 1,u 2,u 3],u 4,u 5,u 6)
  invFun t := ![t.1 0,t.1 1,t.1 2,t.1 3,t.2.1,t.2.2.1,t.2.2.2]
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv t := by
    obtain ⟨r,x,y,z⟩ := t
    change (![r 0,r 1,r 2,r 3],x,y,z) = _
    congr 1
    funext i
    fin_cases i <;> rfl

variable [Fintype V]

theorem word_card : Fintype.card (Word V) = Fintype.card V ^ 7 := by
  rw [Fintype.card_fun, Fintype.card_fin]

theorem sum_two (i j : Fin 7) (hne : i ≠ j) (f : V → V → ℝ) :
    (∑ u : Word V, f (u i) (u j)) =
      (∑ x : V, ∑ y : V, f x y) * (Fintype.card V : ℝ) ^ 5 := by
  obtain ⟨σ, hi, hj⟩ := move_two i j hne
  calc
    _ = ∑ u : Word V, f (reorder σ u 0) (reorder σ u 1) := by
      simp only [reorder_apply, hi, hj]
    _ = ∑ u : Word V, f (u 0) (u 1) := (reorder σ).sum_comp (fun u => f (u 0) (u 1))
    _ = ∑ t : V × V × (Fin 5 → V), f t.1 t.2.1 :=
      Fintype.sum_equiv splitTwo _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_mul]
      apply sum_congr rfl
      intro x _
      rw [Fintype.sum_prod_type, sum_mul]
      apply sum_congr rfl
      intro y _
      simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
      ring

theorem collision_bound :
    (∑ u : Word V, hit (¬ Function.Injective u)) ≤ 21 * (Fintype.card V : ℝ)^6 := by
  let test (u : Word V) (p : Pair7) := u p.val.1 = u p.val.2
  have h (u : Word V) : ¬ Function.Injective u ↔ ∃ p, test u p := by
    constructor
    · intro hnot
      by_contra hn
      apply hnot
      intro i j he
      rcases lt_trichotomy i j with hij|hij|hij
      · exact (hn ⟨⟨(i,j),hij⟩,he⟩).elim
      · exact hij
      · exact (hn ⟨⟨(j,i),hij⟩,he.symm⟩).elim
    · rintro ⟨p,hp⟩ hi
      exact p.property.ne (hi hp)
  calc
    _ ≤ ∑ u : Word V, ∑ p : Pair7, hit (test u p) := by
      apply sum_le_sum
      intro u _
      rw [h u]
      exact hit_exists (test u)
    _ = ∑ _p : Pair7, (Fintype.card V : ℝ)^6 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [show (∑ u : Word V, hit (test u p)) = _ from
        sum_two p.val.1 p.val.2 p.property.ne (fun x y : V => hit (x=y))]
      have same (x : V) : ∑ y : V, hit (x = y) = 1 := by simp [hit]
      simp_rw [same]
      simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
      ring
    _ = _ := by simp [pair_card]

variable (G : Critical V) [LinearOrder V]

/-- Count each edge once, from its smaller endpoint. -/
@[expose] def edgeCount : ℕ := #{p : V × V | p.1 < p.2 ∧ G.adj p.1 p.2}

theorem edgeCount_bound : G.edgeCount ≤ Fintype.card V ^ 2 := by
  unfold edgeCount
  exact (card_le_univ _).trans (by rw [Fintype.card_prod, pow_two])

theorem double_edges :
    (∑ x : V, ∑ y : V, hit (G.adj x y)) = 2 * (G.edgeCount : ℝ) := by
  let a (x y : V) := hit (x < y ∧ G.adj x y)
  have orient : ∑ x, ∑ y, a x y = (G.edgeCount : ℝ) := by
    rw [← Fintype.sum_prod_type']
    unfold a edgeCount
    simp_rw [hit_eq]
    exact sum_boole (R := ℝ) (fun p : V × V => p.1 < p.2 ∧ G.adj p.1 p.2) univ
  have point (x y : V) : hit (G.adj x y) = a x y + a y x := by
    have sym : G.adj y x ↔ G.adj x y := ⟨G.symm,G.symm⟩
    rcases lt_trichotomy x y with h|h|h
    · simp [hit, a, sym, h, h.not_gt]
    · subst y
      simp [hit, a, G.loopless]
    · simp [hit, a, sym, h, h.not_gt]
  simp_rw [point, sum_add_distrib]
  rw [orient, sum_comm, orient]
  ring

/-- On an injective word this is the induced edge count divided by 42. -/
@[expose] def edgeTerm (u : Word V) : ℝ :=
  (∑ p : Pair7, hit (G.adj (u p.val.1) (u p.val.2))) / 42

omit [LinearOrder V] [Fintype V] in
theorem edgeTerm_upper (u : Word V) : G.edgeTerm u ≤ 1 / 2 := by
  unfold edgeTerm
  have h : (∑ p : Pair7, hit (G.adj (u p.val.1) (u p.val.2))) ≤ ∑ _p : Pair7, (1 : ℝ) :=
    sum_le_sum (fun _ _ => hit_le_one _)
  simp [pair_card] at h
  linarith

theorem total_edges :
    ∑ u : Word V, G.edgeTerm u = (G.edgeCount : ℝ) * (Fintype.card V : ℝ)^5 := by
  unfold edgeTerm
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]
  have h (p : Pair7) : (∑ u : Word V, hit (G.adj (u p.val.1) (u p.val.2))) =
      (2 * (G.edgeCount : ℝ)) * (Fintype.card V : ℝ)^5 := by
    rw [sum_two p.val.1 p.val.2 p.property.ne (fun x y => hit (G.adj x y)), G.double_edges]
  simp_rw [h]
  rw [sum_const,card_univ,pair_card,nsmul_eq_mul]
  push_cast
  ring

end Erdos917.Critical

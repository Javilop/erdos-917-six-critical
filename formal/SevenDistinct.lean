module

public import SevenTheorem

/-! Section 5 with seven *distinct* vertices. This gives the expectation identity
in the paper in addition to the direct proof with replacement in SevenAverage. -/

public section
noncomputable section
open Finset Filter
open scoped Classical
namespace Erdos917.Critical
variable {V : Type}

/-- Move two distinct values to any other two distinct values. -/
theorem move_values {a b x y : V} (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ σ : Equiv.Perm V, σ a = x ∧ σ b = y := by
  let σ : Equiv.Perm V := Equiv.swap a x
  have ha : σ a = x := Equiv.swap_apply_left _ _
  have hn : a ≠ σ.symm y := by
    intro he
    exact hxy (ha.symm.trans ((congrArg σ he).trans (σ.apply_symm_apply y)))
  refine ⟨(Equiv.swap b (σ.symm y)).trans σ, ?_, ?_⟩
  · rw [Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne hab hn, ha]
  · rw [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

theorem hit_complement (p : Prop) : hit p + hit (¬p) = 1 := by
  by_cases hp : p <;> simp [hit,hp]

variable [Fintype V]

@[expose] def orderedSum (f : Word V → ℝ) : ℝ :=
  ∑ u, hit (Function.Injective u) * f u

@[expose] def orderedCount (W : Type) [Fintype W] : ℝ :=
  ∑ u : Word W, hit (Function.Injective u)

@[expose] def orderedMean (f : Word V → ℝ) : ℝ := orderedSum f / orderedCount V

@[expose] def pairMass (i j : Fin 7) (x y : V) : ℝ :=
  orderedSum (fun u => hit (u i = x) * hit (u j = y))

theorem pair_uniform (i j : Fin 7) {a b x y : V} (hab : a ≠ b) (hxy : x ≠ y) :
    pairMass i j a b = pairMass i j x y := by
  obtain ⟨σ,rfl,rfl⟩ := move_values hab hxy
  unfold pairMass orderedSum
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) σ)
  intro u
  change _ = hit (Function.Injective (σ ∘ u)) *
    (hit (σ (u i) = σ a) * hit (σ (u j) = σ b))
  have hi : Function.Injective (σ ∘ u) ↔ Function.Injective u :=
    ⟨fun h _ _ e => h (congrArg σ e), fun h => σ.injective.comp h⟩
  rw [hi,σ.injective.eq_iff,σ.injective.eq_iff]

theorem pair_total (i j : Fin 7) {a b : V} (hab : a ≠ b)
    (f : V → V → ℝ) (zero : ∀ x, f x x = 0) :
    orderedSum (fun u => f (u i) (u j)) =
      (∑ x, ∑ y, f x y) * pairMass i j a b := by
  calc
    _ = ∑ u : Word V, ∑ x, ∑ y,
        f x y * (hit (Function.Injective u) * (hit (u i = x) * hit (u j = y))) := by
      unfold orderedSum
      apply sum_congr rfl
      intro u _
      simp [hit,mul_ite,mul_comm]
    _ = ∑ x, ∑ y, f x y * pairMass i j x y := by
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      simp only [pairMass,orderedSum,mul_sum]
    _ = _ := by
      simp only [sum_mul]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases h : x = y
      · subst y
        rw [zero,zero_mul,zero_mul]
      · rw [pair_uniform i j h hab]

theorem pair_count (i j : Fin 7) (ij : i ≠ j) {a b : V} (hab : a ≠ b) :
    orderedCount V =
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) * pairMass i j a b := by
  have pair (x : V) : (∑ y, hit (x ≠ y)) = (Fintype.card V : ℝ) - 1 := by
    have hh := sum_congr (rfl : (univ : Finset V) = univ) (fun y _ => hit_complement (x=y))
    have same : (∑ y, hit (x = y)) = 1 := by simp [hit]
    rw [sum_add_distrib,same,sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
    change (∑ y, hit (¬x = y)) = _
    linarith
  calc
    _ = orderedSum (fun u : Word V => hit (u i ≠ u j)) := by
      unfold orderedCount orderedSum
      apply sum_congr rfl
      intro u _
      by_cases h : Function.Injective u
      · simp [hit,h,h.ne ij]
      · simp [hit,h]
    _ = _ := by
      rw [pair_total i j hab (fun x y => hit (x ≠ y)) (fun x => by simp [hit])]
      simp_rw [pair]
      rw [sum_const,card_univ,nsmul_eq_mul]

theorem count_positive {n : ℕ} (hn : 7 ≤ n) : 0 < orderedCount (Fin n) := by
  let u : Word (Fin n) := Fin.castLE hn
  have h : Function.Injective u := Fin.castLE_injective hn
  exact lt_of_lt_of_le (show 0 < hit (Function.Injective u) by simp [hit,h])
    (single_le_sum (f := fun v : Word (Fin n) => hit (Function.Injective v))
      (fun _ _ => hit_nonneg _) (mem_univ u))

theorem ordered_edges [LinearOrder V] (G : Critical V) :
    orderedSum G.edgeTerm * ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) =
      G.edgeCount * orderedCount V := by
  obtain ⟨a,b,e,_⟩ := G.bad (fun _ => 0)
  have hab := G.adjacent_diff e
  let d := (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)
  have part (p : Pair7) :
      orderedSum (fun u => hit (G.adj (u p.val.1) (u p.val.2))) * d =
        (2 * (G.edgeCount : ℝ)) * orderedCount V := by
    rw [pair_total p.val.1 p.val.2 hab (fun x y => hit (G.adj x y))
      (fun x => by simp [hit,G.loopless]), G.double_edges, pair_count _ _ p.property.ne hab]
    unfold d
    ring
  calc
    _ = (∑ p : Pair7, orderedSum (fun u => hit (G.adj (u p.val.1) (u p.val.2))) * d) / 42 := by
      unfold orderedSum edgeTerm d
      simp only [div_eq_mul_inv,mul_sum,← sum_mul,← mul_assoc]
      rw [sum_comm]
      ring
    _ = _ := by
      simp_rw [part]
      rw [sum_const,card_univ,pair_card,nsmul_eq_mul]
      push_cast
      ring

/-- The exact identity in the last display of Section 5, with no error term. -/
theorem distinct_edges {n : ℕ} (G : Critical (Fin n)) (hn : 7 ≤ n) :
    orderedMean G.edgeTerm = (G.edgeCount : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  apply (div_eq_div_iff (count_positive hn).ne' (by nlinarith)).mpr
  simpa only [Fintype.card_fin] using G.ordered_edges

end Erdos917.Critical

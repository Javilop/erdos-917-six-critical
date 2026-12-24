module

public import SevenPatterns
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Quadratic blocks. Each table includes the root test and returns the zero
vector for a failed test. The two extensions use exactly the same table. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

@[expose] def bilinear {d : ℕ} (Q : Fin d → Fin d → ℝ) (x y : Fin d → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * Q i j * y j

theorem form_left {d : ℕ} {E : Type} [Fintype E] (Q : Fin d → Fin d → ℝ)
    (x : E → Fin d → ℝ) (y : Fin d → ℝ) :
    (∑ e, bilinear Q (x e) y) = bilinear Q (fun i => ∑ e, x e i) y := by
  unfold bilinear
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [sum_mul]

theorem form_right {d : ℕ} {E : Type} [Fintype E] (Q : Fin d → Fin d → ℝ)
    (x : Fin d → ℝ) (y : E → Fin d → ℝ) :
    (∑ e, bilinear Q x (y e)) = bilinear Q x (fun i => ∑ e, y e i) := by
  unfold bilinear
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact (mul_sum _ _ _).symm

/-- A root test and the signed lookup may be combined in any vector table. -/
structure SevenBlock where
  r : ℕ
  k : ℕ
  fit : r + (k + k) = 7
  d : ℕ
  Q : Fin d → Fin d → ℝ
  lookup : ((Fin r ⊕ Fin k) → (Fin r ⊕ Fin k) → Prop) → Fin d → ℝ

namespace SevenBlock
variable (B : SevenBlock)

@[expose] def PSD : Prop := ∀ v, 0 ≤ bilinear B.Q v v

/-- The order on the seven positions is roots, first extension, second extension. -/
@[expose] def index : Fin B.r ⊕ (Fin B.k ⊕ Fin B.k) ≃ Fin 7 :=
  ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv).trans (finCongr B.fit)

@[expose] def select (t : Fin B.k → Fin B.k ⊕ Fin B.k) :
    Fin B.r ⊕ Fin B.k → Fin 7 := fun i => B.index (Sum.map id t i)

@[expose] def vector (p : Pattern 7) (t : Fin B.k → Fin B.k ⊕ Fin B.k) : Fin B.d → ℝ :=
  B.lookup (fun i j => p (B.select t i) (B.select t j))

@[expose] def value (p : Pattern 7) : ℝ :=
  bilinear B.Q (B.vector p Sum.inl) (B.vector p Sum.inr)

variable {V : Type} (G : Critical V)

@[expose] def split : Word V ≃ (Fin B.r → V) × (Fin B.k → V) × (Fin B.k → V) :=
  ((B.index.symm.arrowCongr (Equiv.refl V)).trans
    (Equiv.sumArrowEquivProdArrow _ _ V)).trans
    ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ _ V))

@[expose] def extension (r : Fin B.r → V) (x : Fin B.k → V) : Fin B.d → ℝ :=
  B.lookup (fun i j => G.adj (Sum.elim r x i) (Sum.elim r x j))

theorem split_value (u : Word V) :
    B.value (G.diagram u) =
      bilinear B.Q (B.extension G (B.split u).1 (B.split u).2.1)
                   (B.extension G (B.split u).1 (B.split u).2.2) := by
  unfold value vector extension
  congr 2 <;> funext i j <;> cases i <;> cases j <;> rfl

variable [Fintype V]

/-- Two independent extensions give one quadratic form evaluated at the sum of vectors. -/
theorem conditional (r : Fin B.r → V) :
    (∑ x : Fin B.k → V, ∑ y : Fin B.k → V,
      bilinear B.Q (B.extension G r x) (B.extension G r y)) =
    let v := fun i => ∑ x : Fin B.k → V, B.extension G r x i
    bilinear B.Q v v := by
  simp_rw [form_right]
  exact form_left _ _ _

theorem total (pos : B.PSD) : 0 ≤ ∑ u : Word V, B.value (G.diagram u) := by
  let f (t : (Fin B.r → V) × (Fin B.k → V) × (Fin B.k → V)) :=
    bilinear B.Q (B.extension G t.1 t.2.1) (B.extension G t.1 t.2.2)
  rw [Fintype.sum_equiv B.split _ f (B.split_value G), Fintype.sum_prod_type]
  apply sum_nonneg
  intro r _
  rw [Fintype.sum_prod_type]
  exact (B.conditional G r).symm ▸ pos _

end SevenBlock

/-- Exactly the 57 blocks, independently of their individual dimensions. -/
theorem all_blocks {V : Type} [Fintype V] (G : Critical V)
    (blocks : Fin 57 → SevenBlock) (psd : ∀ i, (blocks i).PSD) :
    0 ≤ ∑ u : Word V, ∑ i, (blocks i).value (G.diagram u) := by
  rw [sum_comm]
  exact sum_nonneg (fun i _ => (blocks i).total G (psd i))

end Erdos917.Critical

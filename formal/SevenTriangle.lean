module

public import SevenPatterns
public import TriangleSign

/-! The T term. The auxiliary equality relation removes root vertices from
the X and Y tests when entries repeat. All other collisions are retained. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical
variable {V : Type}

@[expose] def splitThree : Word V ≃ V × V × V × V × V × V × V where
  toFun u := (u 0,u 1,u 2,u 3,u 4,u 5,u 6)
  invFun t := ![t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1,t.2.2.2.2.2.2]
  left_inv u := by funext i; fin_cases i <;> rfl
  right_inv t := by rfl

theorem sevenfold [Fintype V] (f : Word V → ℝ) :
    ∑ u, f u = ∑ a, ∑ b, ∑ c, ∑ x, ∑ y, ∑ z, ∑ w, f ![a,b,c,x,y,z,w] := by
  rw [← splitThree.symm.sum_comp f]
  simp only [Fintype.sum_prod_type]
  rfl

/-- Mask test at the ordered roots a,b,c, distinguished at a. -/
@[expose] def triX (p q : Pattern 7) (a b c v : Fin 7) : Prop :=
  ¬ q v a ∧ ¬ q v b ∧ ¬ q v c ∧ ¬ p v a

@[expose] def triY (p q : Pattern 7) (a b c v : Fin 7) : Prop :=
  triX p q a b c v ∧ p v b ∧ p v c

@[expose] def triD (p q : Pattern 7) (a b c v : Fin 7) : ℝ :=
  2 * hit (triY p q a b c v) - hit (triX p q a b c v)

@[expose] def triL (p q : Pattern 7) (v : Fin 7) : ℝ :=
  8 * (triD p q 0 1 2 v + triD p q 1 0 2 v) -
    5 * (hit (triY p q 0 1 2 v) + hit (triY p q 1 0 2 v))

/-- The order on the last two positions is Y₂ then Y₁. -/
@[expose] def triangleScore (p q : Pattern 7) : ℝ :=
  hit (p 0 1 ∧ p 0 2 ∧ p 1 2) *
    (1024 * hit (triY p q 0 1 2 3 ∧ triY p q 1 0 2 4 ∧ ¬p 3 4)
      - 256 * (triD p q 0 1 2 3 * triD p q 1 0 2 4) + triL p q 3 * triL p q 4) *
    hit (triY p q 1 0 2 5 ∧ triY p q 0 1 2 6 ∧ p 5 6)

variable [Fintype V] (G : Critical V)

theorem triX_iff (u : Word V) (a b c v : Fin 7) :
    triX (G.diagram u) (fun i j => u i = u j) a b c v ↔ u v ∈ G.X (u a) (u b) (u c) := by
  simp only [triX,diagram,X,mem_filter,mem_univ,true_and,ne_eq]

theorem triY_iff (u : Word V) (a b c v : Fin 7) :
    triY (G.diagram u) (fun i j => u i = u j) a b c v ↔ u v ∈ G.Y (u a) (u b) (u c) := by
  simp only [triY,triX_iff,Y,mem_filter,diagram]

@[expose] def localD (a b c x : V) : ℝ :=
  2 * hit (x ∈ G.Y a b c) - hit (x ∈ G.X a b c)

@[expose] def localL (a b c x : V) : ℝ :=
  8 * (G.localD a b c x + G.localD b a c x) -
    5 * (hit (x ∈ G.Y a b c) + hit (x ∈ G.Y b a c))

@[expose] def localT (a b c x y : V) : ℝ :=
  1024 * hit (x ∈ G.Y a b c ∧ y ∈ G.Y b a c ∧ ¬ G.adj x y)
    - 256 * (G.localD a b c x * G.localD b a c y) + G.localL a b c x * G.localL a b c y

theorem triangle_tuple (a b c x y z w : V) :
    G.evaluate triangleScore ![a,b,c,x,y,z,w] =
      hit (G.Triangle a b c) * G.localT a b c x y *
        hit (z ∈ G.Y b a c ∧ w ∈ G.Y a b c ∧ G.adj z w) := by
  unfold evaluate triangleScore triL triD
  simp only [triY_iff,triX_iff]
  rfl

theorem missing_total (U W : Finset V) :
    (∑ x : V, ∑ y : V, hit (x ∈ U ∧ y ∈ W ∧ ¬G.adj x y)) = (G.miss U W : ℝ) := by
  let p (z : V × V) := z.1 ∈ U ∧ z.2 ∈ W ∧ ¬G.adj z.1 z.2
  let e : Bridge.Missing (fun x : U => fun y : W => G.adj x.val y.val) ≃ {z // p z} :=
    { toFun := fun z => ⟨(z.1.1.val,z.1.2.val),z.1.1.property,z.1.2.property,z.2⟩
      invFun := fun z => ⟨(⟨z.1.1,z.2.1⟩,⟨z.1.2,z.2.2.1⟩),z.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Fintype.sum_prod_type',miss,Fintype.card_congr e,Fintype.card_subtype p]
  change (∑ z, hit (p z)) = _
  simp_rw [hit_eq]
  exact sum_boole (R := ℝ) p univ

theorem localD_total (a b c : V) :
    ∑ x, G.localD a b c x = 2 * ((G.Y a b c).card : ℝ) - (G.X a b c).card := by
  unfold localD
  rw [sum_sub_distrib,← mul_sum,hit_card,hit_card]

theorem localL_total (a b c : V) :
    ∑ x, G.localL a b c x =
      8 * ((∑ x, G.localD a b c x) + ∑ x, G.localD b a c x) -
        5 * (((G.Y a b c).card : ℝ) + (G.Y b a c).card) := by
  unfold localL
  rw [sum_sub_distrib,← mul_sum,← mul_sum,sum_add_distrib,sum_add_distrib,hit_card,hit_card]

theorem localT_total {a b c : V} (h : G.Triangle a b c) : 0 ≤ ∑ x, ∑ y, G.localT a b c x y := by
  unfold localT
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum, ← sum_mul]
  rw [G.missing_total, G.localL_total, G.localD_total,
    G.localD_total]
  have hs := G.signed_triangle h
  dsimp only at hs
  rw [← mul_assoc,← sq]
  exact_mod_cast hs

theorem triangle_total : 0 ≤ ∑ u : Word V, G.evaluate triangleScore u := by
  rw [sevenfold]
  refine sum_nonneg (fun a _ => sum_nonneg (fun b _ => sum_nonneg (fun c _ => ?_)))
  simp_rw [triangle_tuple]
  by_cases h : G.Triangle a b c
  · have one : hit (G.Triangle a b c) = 1 := by simp [hit,h]
    simp only [one,one_mul,← mul_sum,← sum_mul]
    exact mul_nonneg (G.localT_total h)
      (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => hit_nonneg _)))
  · have zero : hit (G.Triangle a b c) = 0 := by simp [hit,h]
    simp [zero]

end Erdos917.Critical

module

public import SevenPatterns
public import FourScore

/-! The four clique-rooted terms. We retain the selector vertex throughout
and restore C only in the two positions that carry the signed score. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

@[expose] def maskPair (r : Row) (s t : Finset Idx) (edge : Prop) : ℤ :=
  let key := 100 * s.card + 10 * t.card + (s ∩ t).card
  if 1 ≤ s.card ∧ s.card ≤ t.card then
    r.c key - (if edge then (r.full key : ℤ) else 0)
  else 0

theorem mask_floor (r : Row) (s t : Finset Idx) (edge : Prop) :
    -3276 ≤ maskPair r s t edge := by
  let k := 100 * s.card + 10 * t.card + (s ∩ t).card
  have a := (r.c_limits k).1
  have b := r.full_max k
  unfold k at a b
  simp only [maskPair]
  split_ifs <;> omega

@[expose] def fourMask (p : Pattern 7) (x : Fin 7) : Finset Idx :=
  univ.filter fun i => ¬p x (rootIndex i)

@[expose] def fourScore (r : Row) (j : ℕ) (p : Pattern 7) : ℝ :=
  hit (rootClique p) *
    (maskPair r (fourMask p 4) (fourMask p 5) (p 4 5) : ℝ) *
    hit ((fourMask p 6).card = j)

variable {V : Type} (G : Critical V)

@[expose] def anchorMask (a : Idx → V) (x : V) : Finset Idx :=
  univ.filter fun i => ¬G.adj x (a i)

@[expose] def anchorValue (r : Row) (a : Idx → V) (z w : V) : ℤ :=
  maskPair r (G.anchorMask a z) (G.anchorMask a w) (G.adj z w)

theorem rectangle_floor (r : Row) (a : Idx → V) (s t : Finset V) :
    -(3276 : ℤ) * s.card * t.card ≤ ∑ z ∈ s, ∑ w ∈ t, G.anchorValue r a z w := by
  calc
    _ = ∑ _ ∈ s, ∑ _ ∈ t, -(3276 : ℤ) := by
      rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
      ring
    _ ≤ _ := sum_le_sum fun _ _ => sum_le_sum fun _ _ => mask_floor _ _ _ _

theorem fourMask_eq (u : Word V) (x : Fin 7) :
    fourMask (G.diagram u) x = G.anchorMask (splitFour u).1 (u x) := by
  ext i
  unfold anchorMask fourMask
  rw [mem_filter,mem_filter,splitFour_root]
  rfl

theorem fourScore_split (r : Row) (j : ℕ) (u : Word V) :
    fourScore r j (G.diagram u) =
      let t := splitFour u
      hit (G.Anchor t.1) * (G.anchorValue r t.1 t.2.1 t.2.2.1 : ℝ) *
        hit ((G.anchorMask t.1 t.2.2.2).card = j) := by
  rw [fourScore,G.diagram_root,G.fourMask_eq,G.fourMask_eq,G.fourMask_eq]
  rfl

variable [Fintype V]

section Frames
variable {G} (K : G.Frame)

theorem outside_value (r : Row) {z : V} (hz : z ∉ K.C) (w : V) :
    G.anchorValue r K.v z w = K.pair r.c r.full z w := by
  have hp : 1 ≤ (G.anchorMask K.v z).card := K.nonzero hz
  simp only [anchorValue,maskPair,hp,true_and]
  rfl

theorem outside_total (r : Row) (sound : r.Sound) :
    -(300000 : ℤ) * ((K.C.card : ℤ) + 1) * (Fintype.card V : ℤ) ≤
      ∑ z ∈ univ \ K.C, ∑ w ∈ univ \ K.C, G.anchorValue r K.v z w := by
  apply (K.score_full r sound).trans
  exact le_of_eq (sum_congr rfl fun _ hz => sum_congr rfl fun w _ =>
    (outside_value K r (mem_sdiff.mp hz).2 w).symm)

/-- The two omitted strips together lose at most 6552 |C| n. -/
theorem restored_pairs (r : Row) (sound : r.Sound) :
    -(306552 : ℤ) * ((K.C.card : ℤ) + 1) * (Fintype.card V : ℤ) ≤
      ∑ z, ∑ w, G.anchorValue r K.v z w := by
  let S := univ \ K.C
  let f := G.anchorValue r K.v
  have first := sum_sdiff (f := fun z => ∑ w, f z w) (subset_univ K.C)
  have second := sum_congr (rfl : S = S) fun z _ => sum_sdiff (f := f z) (subset_univ K.C)
  rw [sum_add_distrib] at second
  have a := G.rectangle_floor r K.v K.C univ
  have b := G.rectangle_floor r K.v S K.C
  rw [card_univ] at a
  have cap : (S.card : ℤ) * K.C.card ≤ (Fintype.card V : ℤ) * K.C.card := by
    exact_mod_cast Nat.mul_le_mul_right _ (card_le_univ S)
  have h := outside_total K r sound
  unfold f S at *
  linarith only [first,second,a,b,cap,h,Int.natCast_nonneg (Fintype.card V)]

end Frames

@[expose] def selector (a : Idx → V) (j : ℕ) : ℝ :=
  ∑ z : V, hit ((G.anchorMask a z).card = j)

theorem selector_limits (a : Idx → V) (j : ℕ) :
    0 ≤ G.selector a j ∧ G.selector a j ≤ Fintype.card V := by
  refine ⟨sum_nonneg (fun _ _ => hit_nonneg _),?_⟩
  calc
    _ ≤ ∑ _z : V, (1 : ℝ) := sum_le_sum (fun _ _ => hit_le_one _)
    _ = _ := by simp

/-- The factor on the last position counts all masks of size j.
It can include members of C because it only multiplies an existing lower bound. -/
@[expose] def anchoredScore (r : Row) (j : ℕ) (a : Idx → V) : ℝ :=
  hit (G.Anchor a) * (∑ z, ∑ w, (G.anchorValue r a z w : ℝ)) * G.selector a j

theorem sum_by_anchor (r : Row) (j : ℕ) :
    (∑ u : Word V, fourScore r j (G.diagram u)) = ∑ a, G.anchoredScore r j a := by
  let f (t : (Idx → V) × V × V × V) :=
    hit (G.Anchor t.1) * (G.anchorValue r t.1 t.2.1 t.2.2.1 : ℝ) *
      hit ((G.anchorMask t.1 t.2.2.2).card = j)
  rw [Fintype.sum_equiv splitFour _ f (G.fourScore_split r j), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  simp only [Fintype.sum_prod_type, f, anchoredScore, selector, ← mul_sum, ← sum_mul]

theorem anchored_floor (r : Row) (j : ℕ) (sound : r.Sound) (b : ℕ) (a : Idx → V) :
    -(306552 : ℝ) * (((b : ℝ) + 1) * (Fintype.card V : ℝ)^2 +
      hit (a ∈ G.exceptional b) * (Fintype.card V : ℝ)^3) ≤ G.anchoredScore r j a := by
  let n : ℝ := Fintype.card V
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have s := G.selector_limits a j
  have sn : G.selector a j ≤ n := s.2
  unfold anchoredScore
  by_cases ha : G.Anchor a
  · rw [show hit (G.Anchor a) = 1 by simp [hit,ha],one_mul]
    by_cases he : a ∈ G.exceptional b
    · rw [hit,ite_eq_left he,one_mul]
      have h := G.rectangle_floor r a univ univ
      rw [card_univ] at h
      have hh : -(3276 : ℝ) * n * n ≤ ∑ z, ∑ w, (G.anchorValue r a z w : ℝ) := by
        unfold n
        exact_mod_cast h
      have lower := mul_le_mul_of_nonneg_right hh s.1
      have cost := mul_le_mul_of_nonneg_right sn (sq_nonneg n)
      change -306552 * (((b : ℝ) + 1) * n ^ 2 + n ^ 3) ≤ _
      linarith only [lower,cost,show 0 ≤ n^3 by positivity,
        show 0 ≤ ((b : ℝ) + 1) * n^2 by positivity]
    · rw [hit,ite_eq_right he,zero_mul,add_zero]
      have good : ∃ K : G.Frame, K.v = a ∧ K.C.card ≤ b := by
        by_contra h
        exact he (G.mem_exceptional.mpr ⟨ha,h⟩)
      obtain ⟨K,rfl,hb⟩ := good
      have hh : -(306552 : ℝ) * ((K.C.card : ℝ) + 1) * n ≤
          ∑ z, ∑ w, (G.anchorValue r K.v z w : ℝ) := by
        unfold n
        exact_mod_cast restored_pairs K r sound
      have lower := mul_le_mul_of_nonneg_right hh s.1
      have cost := mul_le_mul_of_nonneg_left sn
        (show 0 ≤ ((K.C.card : ℝ) + 1) * n by positivity)
      have cap := mul_le_mul_of_nonneg_right (show (K.C.card : ℝ) ≤ b by exact_mod_cast hb)
        (sq_nonneg n)
      change -306552 * (((b : ℝ) + 1) * n ^ 2) ≤ _
      linarith only [lower,cost,cap]
  · have ne : a ∉ G.exceptional b := fun he => ha (G.mem_exceptional.mp he).1
    simp only [hit,ha,ne,ite_false,zero_mul,add_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

theorem four_total (r : Row) (j : ℕ) (sound : r.Sound) (b : ℕ) :
    -(306552 * G.samplingError b) ≤ ∑ u : Word V, fourScore r j (G.diagram u) := by
  rw [G.sum_by_anchor]
  have h := sum_le_sum (s := univ) (fun a _ => G.anchored_floor r j sound b a)
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, ← sum_mul, hit_card] at h
  push_cast at h
  unfold samplingError
  linarith only [h]

end Erdos917.Critical

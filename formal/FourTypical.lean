module

public import FourPositions

/-! Lemma 5 and Corollary 7 without any graph-count hypothesis. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

namespace Packing

variable {V : Type} [Fintype V] (G : Critical V) {r : Idx → V} {η : ℝ}

@[expose] def banned (η : ℝ) : Finset (Idx → V) :=
  univ.biUnion fun j => crowded G η j ∪ low G η j

@[expose] def remove (r : Idx → V) (j : Idx) : Finset V :=
  endpoints (family G (rest j r)) (r j)

@[expose] def cover (r : Idx → V) : Finset V :=
  univ.biUnion fun j => insert (r j) (remove G r j)

theorem banned_bound (pos : 0 < η)
    (small : ∀ t : Triple V, ((heavy G t η).card : ℝ) ≤ η * Fintype.card V) :
    ((banned G η).card : ℝ) ≤ 24 * η * (Fintype.card V : ℝ)^4 := by
  calc
    _ ≤ ∑ j, ((crowded G η j ∪ low G η j).card : ℝ) := by
      unfold banned
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ : Idx, 6 * η * (Fintype.card V : ℝ)^4 := by
      apply sum_le_sum
      intro j _
      have u : ((crowded G η j ∪ low G η j).card : ℝ) ≤
          ((crowded G η j).card : ℝ) + (low G η j).card := by exact_mod_cast card_union_le _ _
      linarith [crowded_bound G pos j small,low_bound G pos j]
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_univ,Idx,Fintype.card_fin]; push_cast; ring

theorem cover_size (good : r ∉ banned G η) :
    ((cover G r).card : ℝ) ≤ 4 * η * Fintype.card V + 4 := by
  calc
    _ ≤ ∑ j, ((insert (r j) (remove G r j)).card : ℝ) := by
      unfold cover
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ : Idx, (η * Fintype.card V + 1) := by
      apply sum_le_sum
      intro j _
      have cap : ((remove G r j).card : ℝ) ≤ η * Fintype.card V := by
        by_contra! h
        have high : r j ∈ heavy G (rest j r) η := mem_filter.mpr ⟨mem_univ _,h⟩
        have c : r ∈ crowded G η j := mem_filter.mpr ⟨mem_univ _,high⟩
        exact good (mem_biUnion.mpr ⟨j,mem_univ _,mem_union.mpr (.inl c)⟩)
      have u : ((insert (r j) (remove G r j)).card : ℝ) ≤ ((remove G r j).card : ℝ) + 1 := by
        exact_mod_cast card_insert_le _ _
      exact u.trans (add_le_add_left cap 1)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_univ,Idx,Fintype.card_fin]; push_cast; ring

theorem many (a : G.Anchor r) (good : r ∉ banned G η) (large : 24 ≤ η * Fintype.card V)
    (j : Idx) : 20 ≤ #{x | x ∉ cover G r ∧ G.adj x (r j)} := by
  have high : 5 * η * Fintype.card V < ((neighbours G (r j)).card : ℝ) := by
    by_contra! h
    have low' : r ∈ low G η j := mem_filter.mpr ⟨mem_univ _,a,h⟩
    exact good (mem_biUnion.mpr ⟨j,mem_univ _,mem_union.mpr (.inr low')⟩)
  have size := cover_size G good
  have spare : (cover G r).card + 20 ≤ (neighbours G (r j)).card := by
    have le : ((cover G r).card : ℝ) + 20 ≤ ((neighbours G (r j)).card : ℝ) := by linarith
    exact_mod_cast le
  have eq : (univ.filter fun x => x ∉ cover G r ∧ G.adj x (r j)) =
      neighbours G (r j) \ cover G r := by
    ext x
    simp [neighbours,and_comm]
  rw [eq]
  have sub := card_le_card_sdiff_add_card (s := neighbours G (r j)) (t := cover G r)
  omega

theorem joint (a : G.Anchor r) {x y : V} {j : Idx}
    (hx : x ∉ cover G r) (ex : G.adj x (r j))
    (hy : y ∉ cover G r) (ey : G.adj y (r j)) :
    ∃ t, (∀ i, t ≠ r i) ∧ G.adj x t ∧ G.adj y t ∧ ∀ i, i ≠ j → G.adj t (r i) := by
  have safe (u : V) (h : u ∉ cover G r) : u ∉ remove G r j :=
    fun m => h (mem_biUnion.mpr ⟨j,mem_univ _,mem_insert_of_mem m⟩)
  obtain ⟨t,xt,yt,f,nj⟩ := alternate G (face_root G a j) ex ey (safe x hx) (safe y hy)
  refine ⟨t,?_,xt,yt,face_adj G j f⟩
  intro i
  by_cases ne : i = j
  · exact ne.symm ▸ nj
  · exact G.adjacent_diff (face_adj G j f i ne)


theorem exceptional_subset (large : 24 ≤ η * Fintype.card V) :
    G.exceptional ⌊4 * η * Fintype.card V + 4⌋₊ ⊆ banned G η := by
  intro r hr
  obtain ⟨clique,no⟩ := G.mem_exceptional.mp hr
  by_contra good
  let K : G.Frame := {
    v := r
    C := cover G r
    clique := @clique
    root := fun i => mem_biUnion.mpr ⟨i,mem_univ _,mem_insert_self _ _⟩
    many := many G clique good large
    joint := by
      intro j x y hx ex hy ey _
      exact joint G clique hx ex hy ey
  }
  exact no ⟨K,rfl,Nat.le_floor (cover_size G good)⟩

end Packing

/-- Lemma 5. At most `24 η n⁴` exceptional ordered cliques, using the
same `4 η n + 4` vertex budget and the same twenty choices at every pivot. -/
theorem typical : Typical := by
  refine ⟨24,by norm_num,?_⟩
  intro η pos _
  obtain ⟨N,hn⟩ := Packing.few_heavy pos
  obtain ⟨M,hm⟩ := exists_nat_gt (24 / η)
  refine ⟨max N M,?_⟩
  intro n big G
  have large : 24 ≤ η * Fintype.card (Fin n) := by
    rw [Fintype.card_fin,mul_comm]
    exact (div_le_iff₀ pos).mp (hm.le.trans (by exact_mod_cast (show M ≤ n by omega)))
  have cap := Packing.banned_bound G pos (by
    intro t
    rw [Fintype.card_fin]
    exact hn n (by omega) G t)
  have ex := Packing.exceptional_subset G large
  rw [Fintype.card_fin] at cap ex
  exact ⟨_,Nat.floor_le (by positivity),(Nat.cast_le.mpr (card_le_card ex)).trans cap⟩

/-- Corollary 7 in uniform epsilon form, counting even non-injective maps. -/
theorem corollary_seven (ε : ℝ) (eps : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : Critical (Fin n),
      (G.fives.card : ℝ) ≤ ε * (n : ℝ)^5 ∧ (G.joins.card : ℝ) ≤ ε * (n : ℝ)^7 :=
  sparse typical ε eps

end Erdos917.Critical

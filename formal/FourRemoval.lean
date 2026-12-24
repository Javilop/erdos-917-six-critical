module

public import FourMatching
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Tripartite

/-! Apply Mathlib's triangle removal theorem to the three copies of the vertex set. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Critical

namespace Packing

open SimpleGraph SimpleGraph.TripartiteFromTriangles

variable {V : Type} (G : Critical V) {t : Triple V} {F : Finset (Triple V)}

theorem edge_disjoint (h : Pack G t F) : ExplicitDisjoint F := by
  constructor
  · intro a b c a' p q
    obtain ⟨e,f,g,_⟩ := h.1 _ p
    exact (h.1 _ q).2.2.2 a e f g
  · intro a b c b' p q
    exact congrArg (fun u : Triple V => u.2.1) (h.2.2 p q rfl)
  · intro a b c c' p q
    exact congrArg (fun u : Triple V => u.2.2) (h.2.1 p q rfl)

theorem prescribed (h : Pack G t F) : NoAccidental F := by
  constructor
  intro a a' b b' c c' p q r
  exact .inl ((h.1 _ p).2.2.2 a (h.1 _ r).1 (h.1 _ q).2.1 (h.1 _ q).2.2.1)

theorem quadratic [Fintype V] (h : Pack G t F) : F.card ≤ (Fintype.card V)^2 := by
  have b : F.card ≤ (univ : Finset (V × V)).card :=
    card_le_card_of_injOn left (fun _ _ => mem_univ _) h.2.1
  simpa [sq] using b

theorem few_packed {η : ℝ} (pos : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ H : Critical (Fin n), ∀ s : Triple (Fin n),
      ((family H s).card : ℝ) ≤ η^2 / 2 * (n : ℝ)^2 := by
  let ε := η^2 / 18
  have ep : 0 < ε := div_pos (pow_pos pos _) (by norm_num)
  have dp := triangleRemovalBound_pos ep
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / triangleRemovalBound ε)
  refine ⟨N,?_⟩
  intro n hn H s
  have large : 1 < (n : ℝ) * triangleRemovalBound ε :=
    (div_lt_iff₀ dp).mp (hN.trans_le (by exact_mod_cast hn))
  have np : 0 < (n : ℝ) := lt_of_lt_of_le (div_pos zero_lt_one dp)
    (hN.le.trans (by exact_mod_cast hn))
  have h := packed H s
  let : ExplicitDisjoint (family H s) := edge_disjoint H h
  let : NoAccidental (family H s) := prescribed H h
  by_contra! excess
  have far : (graph (family H s)).FarFromTriangleFree ε := by
    apply farFromTriangleFree
    simp only [Fintype.card_fin,Nat.cast_pow,Nat.cast_add]
    unfold ε
    linarith
  have triang := far.le_card_cliqueFinset
  rw [card_triangles] at triang
  simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add] at triang
  have quad : ((family H s).card : ℝ) ≤ (n : ℝ)^2 := by
    have q := quadratic H h
    rw [Fintype.card_fin] at q
    exact_mod_cast q
  have strict := mul_lt_mul_of_pos_right large (pow_pos np 2)
  linarith [sq_nonneg (n : ℝ)]

@[expose] def heavy [Fintype V] (t : Triple V) (η : ℝ) : Finset V :=
  univ.filter fun v => η * (Fintype.card V : ℝ) < (endpoints (family G t) v).card

theorem few_heavy {η : ℝ} (pos : 0 < η) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ H : Critical (Fin n), ∀ s : Triple (Fin n),
      ((heavy H s η).card : ℝ) ≤ η * n := by
  obtain ⟨N,bound⟩ := few_packed pos
  refine ⟨max N 1,?_⟩
  intro n hn H s
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  let F := family H s
  have b : (F.card : ℝ) ≤ η^2 / 2 * (n : ℝ)^2 := bound n (by omega) H s
  apply le_of_mul_le_mul_right _ (mul_pos pos np)
  calc
    _ = ∑ _ ∈ heavy H s η, η * n := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ v ∈ heavy H s η, ((endpoints F v).card : ℝ) := by
      apply sum_le_sum
      intro v hv
      have h := (mem_filter.mp hv).2
      rw [Fintype.card_fin] at h
      exact h.le
    _ ≤ ∑ v, ((endpoints F v).card : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ 2 * (F.card : ℝ) := by exact_mod_cast ends_total F
    _ ≤ _ := by linarith

end Packing
end Erdos917.Critical

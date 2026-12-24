module

public import SevenMeans
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-! Compare the bundled relation to the chromatic-number and edge-set
statement, including the convention allowing isolated vertices. -/

public section
noncomputable section
open Finset Filter SimpleGraph
open scoped Classical
namespace Erdos917.Critical
variable {V : Type}

/-- Edge-critical at six in the paper's convention. -/
@[expose] def Six (H : SimpleGraph V) : Prop :=
  H.chromaticNumber = 6 ∧ ∀ e ∈ H.edgeSet,
    (H.deleteEdges {e}).chromaticNumber < H.chromaticNumber

theorem six_colors (H : SimpleGraph V) :
    H.chromaticNumber = 6 ↔ H.Colorable 6 ∧ ¬H.Colorable 5 := by
  simpa [show (5 : ℕ∞) + 1 = 6 by norm_num] using (chromaticNumber_eq_iff_colorable_not_colorable (G := H) (n := 5))

theorem below_six (H : SimpleGraph V) :
    H.chromaticNumber < 6 ↔ H.Colorable 5 := by
  rw [← chromaticNumber_le_iff_colorable]
  simpa [show (5 : ℕ∞) + 1 = 6 by norm_num] using (ENat.lt_add_one_iff (m := H.chromaticNumber) (ENat.natCast_ne_top 5))

/-- The deletion colouring in the six-critical relation comes from the
Mathlib graph obtained by deleting the corresponding unordered edge. -/
@[expose] def fromSix (H : SimpleGraph V) (h : Six H) : Critical V where
  adj := H.Adj
  symm := fun e => e.symm
  loopless := fun x => H.loopless.irrefl x
  bad := by
    intro f
    by_contra! hproper
    exact ((six_colors H).mp h.1).2 ⟨Coloring.mk f (fun {_ _} a => hproper _ _ a)⟩
  delete := by
    intro x y he
    have low := h.2 s(x,y) (H.mem_edgeSet.mpr he)
    rw [h.1] at low
    obtain ⟨f⟩ := (below_six _).mp low
    refine ⟨f, ?_⟩
    intro i j e eq
    apply Sym2.eq_iff.mp
    by_contra hd
    exact f.valid (deleteEdges_adj.mpr ⟨e, fun h' => hd (Set.mem_singleton_iff.mp h')⟩) eq

variable (G : Critical V)

@[expose] def asGraph : SimpleGraph V where
  Adj := G.adj
  symm := ⟨fun _ _ h => G.symm h⟩
  loopless := ⟨G.loopless⟩

theorem six_colorable : G.asGraph.Colorable 6 := by
  obtain ⟨x,y,hxy,_⟩ := G.bad (fun _ => 0)
  obtain ⟨f,hf⟩ := G.delete hxy
  let c (v : V) : Fin 6 := if v = x then 0 else (f v).succ
  refine ⟨Coloring.mk c ?_⟩
  intro i j e
  have ne := G.adjacent_diff e
  by_cases hi : i = x
  · have hj : j ≠ x := fun h => ne (hi.trans h.symm)
    simp [c,hi,hj]
    exact (Fin.succ_ne_zero _).symm
  by_cases hj : j = x
  · simp [c,hi,hj]
  simp only [c,ite_eq_right hi,ite_eq_right hj]
  intro eq
  rcases hf e (Fin.succ_injective _ eq) with h|h
  · exact hi h.1
  · exact hj h.2

theorem asGraph_six : Six G.asGraph := by
  have eq : G.asGraph.chromaticNumber = 6 := by
    refine (six_colors G.asGraph).mpr ⟨G.six_colorable, ?_⟩
    rintro ⟨c⟩
    obtain ⟨i,j,h,he⟩ := G.bad c
    exact c.valid h he
  refine ⟨eq, ?_⟩
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    intro hxy
    rw [eq]
    obtain ⟨f,hf⟩ := G.delete (G.asGraph.mem_edgeSet.mp hxy)
    apply (below_six _).mpr
    refine ⟨Coloring.mk f ?_⟩
    intro i j h he
    obtain ⟨edge,rest⟩ := deleteEdges_adj.mp h
    exact rest (Set.mem_singleton_iff.mpr (Sym2.eq_iff.mpr (hf edge he)))

theorem edges_agree [Fintype V] [LinearOrder V] :
    G.edgeCount = G.asGraph.edgeSet.ncard := by
  rw [← G.asGraph.coe_edgeFinset, Set.ncard_coe_finset, edgeCount]
  apply card_bij (fun p _ => s(p.1,p.2))
  · intro p hp
    exact mem_edgeFinset.mpr (G.asGraph.mem_edgeSet.mpr (mem_filter.mp hp).2.2)
  · intro p hp q hq he
    obtain ⟨h1,_⟩ := (mem_filter.mp hp).2
    obtain ⟨h2,_⟩ := (mem_filter.mp hq).2
    rcases Sym2.eq_iff.mp he with ⟨a,b⟩|⟨a,b⟩
    · exact Prod.ext a b
    · rw [a,b] at h1
      exact (h2.not_gt h1).elim
  · intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro he
      have h := G.asGraph.mem_edgeSet.mp (mem_edgeFinset.mp he)
      rcases lt_or_gt_of_ne (G.adjacent_diff h) with hxy|hyx
      · exact ⟨(x,y),mem_filter.mpr ⟨mem_univ _,hxy,h⟩,rfl⟩
      · exact ⟨(y,x),mem_filter.mpr ⟨mem_univ _,hyx,G.symm h⟩,Sym2.eq_iff.mpr (.inr ⟨rfl,rfl⟩)⟩

/-- Equality of the two sets of attainable edge counts. -/
theorem attainable_eq (n : ℕ) :
    attainable n = {m | ∃ H : SimpleGraph (Fin n), Six H ∧ H.edgeSet.ncard = m} := by
  ext m
  constructor
  · rintro ⟨G,rfl⟩
    exact ⟨G.asGraph,G.asGraph_six,G.edges_agree.symm⟩
  · rintro ⟨H,h,rfl⟩
    exact ⟨fromSix H h,(fromSix H h).edges_agree⟩

@[expose] def maximumSix (n : ℕ) : ℕ :=
  sSup {m | ∃ H : SimpleGraph (Fin n), Six H ∧ H.edgeSet.ncard = m}

theorem maximum_eq (n : ℕ) : maximumSix n = f6 n := by
  rw [f6,attainable_eq]
  rfl

theorem graph_limsup (B : Row.B.Sound) (C : Row.C.Sound)
    (factors : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 153 500) :
    limsup (fun n : ℕ => (maximumSix n : ℝ) / (n : ℝ)^2) atTop ≤ 153 / 500 := by
  simp_rw [maximum_eq]
  exact paper_limsup B C factors test

/-- The alternative convention also requires a drop upon deleting each vertex. -/
@[expose] def strictSix (H : SimpleGraph V) : Prop :=
  Six H ∧ ∀ x : V, ((⊤ : H.Subgraph).deleteVerts {x}).coe.chromaticNumber <
    (⊤ : H.Subgraph).coe.chromaticNumber

@[expose] def strictMaximum (n : ℕ) : ℕ :=
  sSup {m | ∃ H : SimpleGraph (Fin n), strictSix H ∧ H.edgeSet.ncard = m}

theorem strict_le (n : ℕ) : strictMaximum n ≤ f6 n := by
  apply csSup_le'
  rintro m ⟨H,h,e⟩
  apply le_csSup (attainable_bounded n)
  rw [attainable_eq]
  exact ⟨H,h.1,e⟩

theorem strict_limsup (B : Row.B.Sound) (C : Row.C.Sound)
    (factors : ∀ i, (dataRaw i).HasLDL) (test : IntegerCheck dataRaw 153 500) :
    limsup (fun n : ℕ => (strictMaximum n : ℝ) / (n : ℝ)^2) atTop ≤ 153 / 500 := by
  have t := data_test (by decide) test
  push_cast at t
  obtain ⟨R,hR,bound⟩ := uniform_certificate (by norm_num) dataBlocks B C (data_psd factors) t
  apply le_of_forall_pos_le_add
  intro ε he
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x := (0 : ℝ)) (fun _ => by positivity))
  filter_upwards [eventual_f6 typical (by norm_num) hR bound ε he] with n hn
  exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast strict_le n) (sq_nonneg _)) hn

end Erdos917.Critical

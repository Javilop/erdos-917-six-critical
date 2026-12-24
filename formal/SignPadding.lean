module

public import SignAtoms

/-! Represent every group by nine positions, allowing filler tokens of zero cost. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Sweep
open Erdos917.Critical

open Atom

structure Nine (α : Type) where
  core : α
  parent : I → α
  contact : I → α

@[expose] def Nine.total {α : Type} (P : Nine α) (f : α → ℤ) : ℤ :=
  f P.core + (∑ k, f (P.parent k)) + ∑ k, f (P.contact k)

@[expose] def slots (A : Shape) : Finset I := A.T ∪ A.L
@[expose] def atIndex (A : Shape) (i : Idx) : Finset I :=
  (slots A).filter fun k => A.idx k = i

@[expose] def pad (A : Shape) (q : ℕ) : Nine Atom :=
  ⟨large (vertex A none),
    fun k => if k ∈ A.L then large (vertex A (some k)) else blank,
    fun k => if k ∈ slots A then
      if flag q k then spare (A.idx k) else small (A.idx k)
    else blank⟩

@[expose] def Fits (A : Shape) (q : ℕ) : Prop :=
  ∀ i, ((atIndex A i).filter fun k => flag q k = true).card = A.extra i

variable (A : Shape)

theorem index_same (h : A.Valid) {k : Idx} (hk : k ∈ A.T) : A.idx k = k := by
  by_contra ne
  exact (mem_sdiff.mp (h.2.2.2.1 ((h.2.2.2.2.1 k).mpr ne))).2 hk

theorem slot_count (h : A.Valid) (i : Idx) : (atIndex A i).card = A.contacts i := by
  have sep : Disjoint A.T A.L :=
    disjoint_left.mpr fun _ ht hl => (mem_sdiff.mp (h.2.2.2.1 hl)).2 ht
  have touched : ∑ k ∈ A.T, (if A.idx k = i then 1 else 0 : ℕ) =
      if i ∈ A.T then 1 else 0 := by
    calc
      _ = ∑ k ∈ A.T, (if k = i then 1 else 0 : ℕ) :=
        sum_congr rfl fun _ hk => by simp only [index_same A h hk]
      _ = _ := by simp
  have left : (atIndex A i).card = ∑ k ∈ A.T ∪ A.L, (if A.idx k = i then 1 else 0 : ℕ) := by
    rw [sum_boole,Nat.cast_id,atIndex,slots]
  have right : A.contacts i = ∑ x ∈ A.nodes, (if i ∈ A.hit x then 1 else 0 : ℕ) := by
    rw [sum_boole,Nat.cast_id,Shape.contacts]
  rw [left,right,sum_union sep,touched,Shape.nodes,sum_insert (by simp),
    sum_image (by exact Option.some_injective _ |>.injOn)]
  by_cases ht : i ∈ A.T <;> simp [Shape.hit,eq_comm,Idx,ht]

theorem flags (f : I → Bool) : ∃ q : ℕ, q < 16 ∧ ∀ k, flag q k = f k := by
  have enum : ∀ a b c d : Bool, ∃ q : Fin 16,
      flag q.val 0 = a ∧ flag q.val 1 = b ∧ flag q.val 2 = c ∧ flag q.val 3 = d := by decide
  obtain ⟨q,a,b,c,d⟩ := enum (f 0) (f 1) (f 2) (f 3)
  refine ⟨q,q.isLt,?_⟩
  intro k
  rcases (by decide : ∀ k : I, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) k with rfl|rfl|rfl|rfl <;> assumption

theorem completion (h : A.Valid) : ∃ q : ℕ, q < 16 ∧ Fits A q := by
  have can (i : Idx) : ∃ s ⊆ atIndex A i, s.card = A.extra i :=
    le_card_iff_exists_subset_card.mp (by rw [slot_count A h]; exact h.2.2.2.2.2.2 i)
  let D := fun i => (can i).choose
  obtain ⟨q,small,truth⟩ := flags (fun k => decide (k ∈ D (A.idx k)))
  refine ⟨q,small,?_⟩
  intro i
  have eq : (atIndex A i).filter (fun k => flag q k = true) = D i := by
    ext k
    rw [mem_filter,truth,decide_eq_true_eq]
    constructor
    · rintro ⟨hk,mem⟩
      rw [(mem_filter.mp hk).2] at mem
      exact mem
    · intro mem
      have hk := (can i).choose_spec.1 mem
      exact ⟨hk,by rw [(mem_filter.mp hk).2]; exact mem⟩
  rw [eq]
  exact (can i).choose_spec.2

theorem sum_contacts {q : ℕ} (h : A.Valid) (fit : Fits A q)
    (f : Atom → ℤ) (zero : f blank = 0) :
    ∑ k, f ((pad A q).contact k) =
    (∑ i, (A.singles i : ℤ) * f (small i)) + ∑ i, (A.extra i : ℤ) * f (spare i) := by
  let g (k : I) := if flag q k then f (spare (A.idx k)) else f (small (A.idx k))
  have start : ∑ k, f ((pad A q).contact k) = ∑ k ∈ slots A, g k := by
    rw [← univ_inter (slots A),← sum_ite_mem]
    apply sum_congr rfl
    intro k _
    unfold pad g
    simp only
    split_ifs <;> simp [zero]
  rw [start,← sum_fiberwise (slots A) A.idx g,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  let B := atIndex A i
  let p := fun k => flag q k = true
  have yes : (B.filter p).card = A.extra i := fit i
  have no : (B.filter fun k => ¬p k).card = A.singles i := by
    have d := card_filter_add_card_filter_not (s := B) p
    have b : B.card = A.contacts i := slot_count A h i
    unfold Shape.singles
    omega
  have one : ∑ k ∈ B.filter p, g k = (A.extra i : ℤ) * f (spare i) := by
    rw [← yes,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro k hk
    have ht := (mem_filter.mp hk).2
    have eq := (mem_filter.mp (mem_filter.mp hk).1).2
    unfold g
    rw [ite_eq_left ht,eq]
  have two' : ∑ k ∈ B.filter (fun k => ¬p k), g k = (A.singles i : ℤ) * f (small i) := by
    rw [← no,← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro k hk
    have ht := (mem_filter.mp hk).2
    have eq := (mem_filter.mp (mem_filter.mp hk).1).2
    unfold g
    rw [ite_eq_right ht,eq]
  change ∑ k ∈ B, g k = _
  rw [← sum_filter_add_sum_filter_not B p g,one,two',add_comm]

theorem pad_tally {q : ℕ} (h : A.Valid) (fit : Fits A q)
    (f : Atom → ℤ) (zero : f blank = 0) : (pad A q).total f = tally A f := by
  have parents : ∑ k, f ((pad A q).parent k) = ∑ k ∈ A.L, f (large (vertex A (some k))) := by
    rw [← univ_inter A.L,← sum_ite_mem]
    apply sum_congr rfl
    intro k _
    by_cases h : k ∈ A.L <;> simp [pad,h,zero]
  rw [Nine.total,parents,sum_contacts A h fit f zero,tally,Shape.nodes,sum_insert (by simp),
    sum_image (by exact Option.some_injective _ |>.injOn)]
  simp only [pad,add_assoc]

theorem pad_bill (B : Shape) (r : Row) {p q : ℕ} (ha : A.Valid) (hb : B.Valid)
    (fp : Fits A p) (fq : Fits B q) :
    (pad A p).total (fun x => (pad B q).total (gain r x)) = A.bill B r := by
  have right (x : Atom) : (pad B q).total (gain r x) = tally B (gain r x) :=
    pad_tally B hb fq _ (by cases x <;> rfl)
  simp_rw [right]
  rw [pad_tally A ha fp _ (by simp [tally,gain]),bill_expansion]

end Erdos917.Sweep

module

public import SignHeaders

/-! The header validator covers every valid shape and all four-bit choices of completion. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Sweep
open Erdos917.Critical


open Atom

variable (A : Shape)

theorem gate_valid (h : A.Valid) (j : I) : gate A j = true := by
  by_cases hj : j ∈ A.S
  · simp [gate,hj]
  have hr := card_pos.mpr (h.2.2.2.2.2.1 j hj)
  have ne : Nat.beq (A.R j).card 0 = false := by
    rw [← Bool.not_eq_true,Nat.beq_eq]
    omega
  simp [gate,ne]

theorem active_valid (h : A.Valid) : active A = true := by
  have two : (!(Nat.beq A.S.card 2) || Nat.beq A.T.card 0) = true := by
    by_cases h2 : A.S.card = 2
    · simp [h.2.2.1 h2]
    · have ne : Nat.beq A.S.card 2 = false := by rwa [← Bool.not_eq_true,Nat.beq_eq]
      simp [ne]
  simp [active,gate_valid A h,two,h.1]

theorem mem_fixed (x : Option I) (j k : I) : k ∈ fixed A x j ↔ A.Forces x j k := by
  by_cases h : j ∈ A.mask x
  · simp [fixed,Shape.Forces,h]
  cases x with
  | none =>
    by_cases hr : (A.R j).card = 1
    · obtain ⟨i,hi⟩ := card_eq_one.mp hr
      simp [fixed,Shape.Forces,h,hi,eq_comm]
    · have ne : A.R j ≠ {k} := by
        intro he
        exact hr (by rw [he,card_singleton])
      simp [fixed,Shape.Forces,h,hr,ne]
  | some i => simp [fixed,Shape.Forces,h,eq_comm]

theorem all_fixed (x : Option I) :
    fixed A x 0 ∪ fixed A x 1 ∪ fixed A x 2 ∪ fixed A x 3 = A.F x := by
  ext k
  simp [mem_fixed,Shape.F,any_four]

theorem computed_eq (x : Option I) : computed A x = vertex A x := by
  simp only [computed,vertex,all_fixed]
  congr 1
  · ext k
    simp
  · ext k
    cases x <;> simp [Shape.Special]
  · funext j
    ext k
    simp [mem_fixed]

theorem label_spec {d : Sheet} {t i : ℕ} (k : I) (h : checkLabel d t i A k = true) :
    read t (d.parent k) i = serial (if k ∈ A.L then large (vertex A (some k)) else blank) ∧
    read t (d.ordinary k) i = serial (if k ∈ slots A then small (A.idx k) else blank) ∧
    read t (d.surplus k) i = serial (if k ∈ slots A then spare (A.idx k) else blank) := by
  simpa only [checkLabel,Bool.and_eq_true,sameCell_true,computed_eq,and_assoc] using h

theorem header_spec {d : Sheet} {t i : ℕ} (h : checkHeader d t i = true)
    (ha : (header i).Valid) (p : ℕ) : Represents d t (header i) i p := by
  simp only [checkHeader,active_valid _ ha,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    sameCell_true,computed_eq] at h
  rcases h with ⟨⟨⟨⟨hc,h0⟩,h1⟩,h2⟩,h3⟩
  have all (k : I) : checkLabel d t i (header i) k = true := by
    rcases four_indices k with rfl|rfl|rfl|rfl <;> assumption
  have each (k : I) := label_spec _ k (all k)
  simp only [Represents,decode,Nine.map,pad,columns]
  rw [Nine.mk.injEq]
  refine ⟨hc,?_,?_⟩
  · funext k
    exact (each k).1
  · funext k
    cases hf : flag p k with
    | false =>
      simpa only [read,contact,hf,Bool.false_eq_true,ite_false] using (each k).2.1
    | true =>
      simpa only [read,contact,hf,ite_true] using (each k).2.2

theorem complete_sheet {d : Sheet} {t : ℕ} (hc : Covers (checkHeader d t) 0 dim) :
    CompleteSheet d t := by
  intro B h
  refine ⟨number B,number_lt B,?_⟩
  intro p
  have good : (header (number B)).Valid := by
    rw [header_eq B h]
    exact bare_valid B h
  have repr := header_spec (hc _ (Nat.zero_le _) (number_lt B)) good p
  rwa [header_eq B h,Represents,bare_pad] at repr

end Erdos917.Sweep

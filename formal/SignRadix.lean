module

public import SignSemantic

/-! An exact radix-six description of the centre, used parent labels and touched positions. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Sweep
open Erdos917.Critical


/-- Absent, unused, or assigned to contact `i` with digit `2+i`. -/
@[expose] def choice (A : Shape) (k : I) : ℕ :=
  if k ∈ A.S then if k ∈ slots A then (A.idx k).val + 2 else 1 else 0

@[expose] def number (A : Shape) : ℕ :=
  choice A 0 + 6*choice A 1 + 36*choice A 2 + 216*choice A 3

@[expose] def place (n : ℕ) (k : I) : ℕ := n / 6^k.val % 6

@[expose] def header (n : ℕ) : Shape :=
  ⟨univ.filter (fun k => place n k ≠ 0),
    univ.filter (fun k => place n k = k.val + 2),
    univ.filter (fun k => 2 ≤ place n k ∧ place n k ≠ k.val + 2),
    fun k => if 2 ≤ place n k then ⟨(place n k - 2)%4, Nat.mod_lt _ (by decide)⟩ else k,
    fun _ => 0⟩

@[expose] def bare (A : Shape) : Shape := { A with extra := fun _ => 0 }

variable (A : Shape)

theorem choice_lt (k : I) : choice A k < 6 := by
  have h : (A.idx k).val < 4 := (A.idx k).isLt
  unfold choice
  split_ifs <;> omega

theorem number_lt : number A < dim := by
  have a := choice_lt A 0
  have b := choice_lt A 1
  have c := choice_lt A 2
  have d := choice_lt A 3
  unfold number dim
  omega

theorem extract (k : I) : place (number A) k = choice A k := by
  have a := choice_lt A 0
  have b := choice_lt A 1
  have c := choice_lt A 2
  have d := choice_lt A 3
  rcases four_indices k with rfl|rfl|rfl|rfl <;> norm_num [place,number] <;> omega

theorem choice_present (k : I) : choice A k ≠ 0 ↔ k ∈ A.S := by
  unfold choice
  split_ifs <;> simp_all

theorem slot_present (h : A.Valid) {k : I} (hk : k ∈ slots A) : k ∈ A.S := by
  rcases mem_union.mp hk with t|l
  · exact h.2.1 t
  · exact (mem_sdiff.mp (h.2.2.2.1 l)).1

theorem choice_used (h : A.Valid) (k : I) : 2 ≤ choice A k ↔ k ∈ slots A := by
  have hk := @slot_present A h k
  unfold choice
  split_ifs <;> simp_all

theorem choice_used_eq (h : A.Valid) {k : I} (hk : k ∈ slots A) :
    choice A k = (A.idx k).val + 2 := by simp [choice,slot_present A h hk,hk]

theorem choice_touch (h : A.Valid) (k : I) : choice A k = k.val + 2 ↔ k ∈ A.T := by
  constructor
  · intro eq
    have hk := (choice_used A h k).mp (by omega)
    rw [choice_used_eq A h hk] at eq
    have he : A.idx k = k := Fin.ext (by omega)
    exact (mem_union.mp hk).resolve_right (fun l => (h.2.2.2.2.1 k).mp l he)
  · intro ht
    rw [choice_used_eq A h (mem_union_left _ ht),index_same A h ht]

theorem choice_parent (h : A.Valid) (k : I) :
    2 ≤ choice A k ∧ choice A k ≠ k.val + 2 ↔ k ∈ A.L := by
  rw [choice_used A h,ne_eq,choice_touch A h,slots,mem_union]
  exact ⟨fun p => p.1.resolve_left p.2, fun l => ⟨Or.inr l,(mem_sdiff.mp (h.2.2.2.1 l)).2⟩⟩

theorem header_eq (h : A.Valid) : header (number A) = bare A := by
  unfold header bare
  congr 1
  · ext k
    simp only [mem_filter,mem_univ,true_and,extract,choice_present]
  · ext k
    simp only [mem_filter,mem_univ,true_and,extract,choice_touch A h]
  · ext k
    simp only [mem_filter,mem_univ,true_and,extract,choice_parent A h]
  · funext k
    simp only [extract]
    split
    · next hu =>
      apply Fin.ext
      change (choice A k - 2)%4 = (A.idx k).val
      rw [choice_used_eq A h ((choice_used A h k).mp hu),Nat.add_sub_cancel]
      exact Nat.mod_eq_of_lt (A.idx k).isLt
    · next hu =>
      symm
      by_contra hn
      exact hu ((choice_used A h k).mpr (mem_union_right _ ((h.2.2.2.2.1 k).mpr hn)))

theorem bare_valid (h : A.Valid) : (bare A).Valid :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,fun _ => Nat.zero_le _⟩

theorem bare_pad (p : ℕ) : pad (bare A) p = pad A p := rfl

end Erdos917.Sweep

module

public import SignAtoms

/-! Integer coordinates of the tokens, their four pivot masks and their ordered prices. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Sweep
open Erdos917.Critical

open Atom

structure Cell where
  tag : ℕ
  s : ℕ
  t : ℕ
  parent : ℕ
  special : ℕ
  f : ℕ
  piv : ℕ
  deriving DecidableEq

@[expose] def assemble (a b c d : ℕ) := a + 16*b + 256*c + 4096*d
@[expose] def digit (n : ℕ) (i : I) := n / 16^i.val % 16
@[expose] def box (v : ℕ) (i : ℕ) := v / 16^i % 16

@[expose] def contents (t i : ℕ) : Cell :=
  let v := (t >>> (40*i)) % (1 <<< 40)
  ⟨box v 0,box v 1,box v 2,box v 3,box v 4,box v 5,v / 16777216⟩

@[expose] def bits (a b c d : Bool) :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

@[expose] def mask (S : Finset I) : ℕ :=
  bits (decide (0 ∈ S)) (decide (1 ∈ S)) (decide (2 ∈ S)) (decide (3 ∈ S))

@[expose] def pop (m : ℕ) := m%2 + (m/2)%2 + (m/4)%2 + (m/8)%2

@[expose] def serial : Atom → Cell
  | blank => ⟨0,0,0,0,0,0,0⟩
  | large a => ⟨1,mask a.S,mask a.T,mask a.parent,mask a.special,mask a.F,
      assemble (mask (a.forced 0)) (mask (a.forced 1)) (mask (a.forced 2)) (mask (a.forced 3))⟩
  | small i => ⟨2,mask {i},0,0,0,0,0⟩
  | spare i => ⟨3,mask {i},0,0,0,0,0⟩

theorem mask_lt (S : Finset I) : mask S < 16 := by
  exact (by decide : ∀ a b c d, bits a b c d < 16) _ _ _ _

theorem pop_mask (S : Finset I) : pop (mask S) = S.card := by
  have count : ∑ i : I, (if i ∈ S then 1 else 0 : ℕ) = S.card := by simp
  rw [← count,Fin.sum_univ_four]
  have read : ∀ a b c d, pop (bits a b c d) = a.toNat+b.toNat+c.toNat+d.toNat := by decide
  unfold mask
  rw [read]
  simp [Bool.toNat]

theorem mask_inter (S T : Finset I) : mask (S ∩ T) = mask S &&& mask T := by
  have gate : ∀ a b c d e f g h, bits (a && e) (b && f) (c && g) (d && h) =
      bits a b c d &&& bits e f g h := by decide
  simp only [mask,mem_inter,Bool.decide_and,gate]

theorem mask_nonempty (S : Finset I) : mask S ≠ 0 ↔ S.Nonempty := by
  rw [← card_pos,← pop_mask]
  exact (by decide : ∀ n : Fin 16, n.val ≠ 0 ↔ 0 < pop n.val) ⟨_,mask_lt S⟩

theorem overlap (S T : Finset I) : mask S &&& mask T ≠ 0 ↔ (S ∩ T).Nonempty := by
  rw [← mask_inter,mask_nonempty]

theorem four_indices : ∀ i : I, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide

theorem nibble (a : I → ℕ) (cap : ∀ i, a i < 16) (i : I) :
    digit (assemble (a 0) (a 1) (a 2) (a 3)) i = a i := by
  have h0 := cap 0
  have h1 := cap 1
  have h2 := cap 2
  have h3 := cap 3
  rcases four_indices i with rfl|rfl|rfl|rfl <;> norm_num [digit,assemble] <;> omega

theorem pivot_read (a : Vertex) (j : I) : digit (serial (large a)).piv j = mask (a.forced j) :=
  nibble (fun i => mask (a.forced i)) (fun _ => mask_lt _) j

@[expose] def conflict (a b : Cell) : Prop :=
  (∃ j : I, digit a.piv j &&& digit b.piv j ≠ 0) ∨
    a.special &&& b.parent ≠ 0 ∨ a.parent &&& b.special ≠ 0 ∨ a.special &&& b.special ≠ 0

@[expose] def blocked (a b : Cell) : Bool :=
  let overlapAt := fun j => !Nat.beq (digit a.piv j &&& digit b.piv j) 0
  overlapAt 0 || overlapAt 1 || overlapAt 2 || overlapAt 3 ||
    !(Nat.beq (a.special &&& b.parent) 0) || !(Nat.beq (a.parent &&& b.special) 0) ||
    !(Nat.beq (a.special &&& b.special) 0)

theorem any_four (p : I → Prop) :
    (∃ j, p j) ↔ p 0 ∨ p 1 ∨ p 2 ∨ p 3 := by
  constructor
  · rintro ⟨j,h⟩
    rcases four_indices j with rfl|rfl|rfl|rfl <;> tauto
  · rintro (h|h|h|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩

theorem blocked_iff (a b : Vertex) : blocked (serial (large a)) (serial (large b)) = true ↔ clash a b := by
  have h (x y : Cell) : blocked x y = true ↔ conflict x y := by
    have neq (n : ℕ) : Nat.beq n 0 = false ↔ n ≠ 0 := by
      rw [← Bool.not_eq_true,Nat.beq_eq]
    simp [blocked,conflict,any_four,or_assoc,neq]
  rw [h,conflict]
  simp only [pivot_read]
  simp only [serial,overlap,clash]

@[expose] def amount (r : Row) (a b : Cell) : ℤ :=
  if a.tag = 0 ∨ a.tag = 3 ∨ b.tag = 0 then 0
  else if b.tag = 3 then
    if a.tag = 2 then (if b.s = a.s then -(r.u : ℤ) else 0)
    else (if a.f &&& b.s ≠ 0 then -(r.p (pop a.s) : ℤ) else 0)
  else
    let x := pop a.s
    let y := pop b.s
    if x ≤ y then
      let k := 100*x + 10*y + pop (a.s &&& b.s)
      let p := (r.p x * pop (a.f &&& b.t) + r.p y * pop (b.f &&& a.t)) /
        (1 + if x = y then 1 else 0)
      r.c k - (if a.tag = 1 ∧ b.tag = 1 ∧ blocked a b = false
        then ((r.b k - p : ℕ) : ℤ) else 0)
    else 0

theorem singleton_eq (i j : I) : mask {i} = mask {j} ↔ i = j := by
  rcases four_indices i with rfl|rfl|rfl|rfl <;>
    rcases four_indices j with rfl|rfl|rfl|rfl <;> decide

theorem amount_large (r : Row) (a b : Vertex) :
    amount r (serial (large a)) (serial (large b)) = gain r (large a) (large b) := by
  have h : blocked (serial (large a)) (serial (large b)) = false ↔ ¬clash a b := by
    rw [← blocked_iff]
    simp
  simp only [serial] at h
  simp only [amount,serial,h,← mask_inter,pop_mask,gain,Shape.base,Shape.key,feeLeft,price]
  split_ifs <;> simp_all

theorem amount_eq (r : Row) (x y : Atom) : amount r (serial x) (serial y) = gain r x y := by
  cases x <;> cases y
  case large.large a b => exact amount_large r a b
  all_goals simp [amount,serial,gain,Shape.base,Shape.key,← mask_inter,pop_mask,singleton_eq,
    mask_nonempty,Finset.Nonempty]

end Erdos917.Sweep

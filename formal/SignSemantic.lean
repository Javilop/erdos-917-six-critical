module

public import SignScalar
public import SignMatrix

/-! From a packed lower bound and the exact cell identities to Row.Sound. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Sweep
open Erdos917.Critical


namespace Nine

variable {α β : Type} (P : Nine α) (Q : Nine β)

@[expose] def map (f : α → β) : Nine β :=
  ⟨f P.core,fun k => f (P.parent k),fun k => f (P.contact k)⟩

theorem map_total (f : α → β) (g : β → ℤ) :
    (P.map f).total g = P.total (fun a => g (f a)) := rfl

theorem total_add (f g : α → ℤ) :
    P.total (fun a => f a + g a) = P.total f + P.total g := by
  simp only [total,sum_add_distrib]
  ac_rfl

theorem total_const (u : ℤ) : P.total (fun _ => u) = 9*u := by
  simp only [total,Fin.sum_univ_four]
  omega

theorem total_sum (f : α → I → ℤ) :
    P.total (fun x => ∑ i, f x i) = ∑ i, P.total (fun x => f x i) := by
  simp only [total,sum_add_distrib]
  exact congrArg₂ (· + ·) (congrArg (_ + ·) (sum_comm)) (sum_comm)

theorem total_comm (f : α → β → ℤ) :
    P.total (fun x => Q.total (f x)) = Q.total (fun y => P.total fun x => f x y) := by
  change P.total (fun x => f x Q.core + (∑ i, f x (Q.parent i)) + ∑ i, f x (Q.contact i)) =
    P.total (fun x => f x Q.core) + (∑ i, P.total (fun x => f x (Q.parent i))) +
    ∑ i, P.total (fun x => f x (Q.contact i))
  rw [total_add,total_add,total_sum,total_sum]

end Nine

@[expose] def decode (d : Sheet) (t i p : ℕ) : Nine Cell :=
  (columns d p).map (fun x => contents t (code x i))

@[expose] def Represents (d : Sheet) (t : ℕ) (A : Shape) (i p : ℕ) : Prop :=
  decode d t i p = (pad A p).map serial

@[expose] def CompleteSheet (d : Sheet) (t : ℕ) : Prop :=
  ∀ A : Shape, A.Valid → ∃ i, i < dim ∧ ∀ p, Represents d t A i p

@[expose] def expense (r : Row) (P Q : Nine Cell) : ℤ :=
  P.total (fun x => Q.total (amount r x))

theorem scalar_value {r : Row} {m t : ℕ} (hm : MatrixOK r m t)
    (d : Sheet) (p q i j : ℕ) :
    (scalar d m p q i j : ℤ) = 81*(bias : ℤ) +
      expense r (decode d t i p) (decode d t j q) +
      expense r (decode d t j q) (decode d t i p) := by
  let f := fun x y => amount r (contents t (code x i)) (contents t (code y j))
  let g := fun y x => amount r (contents t (code y j)) (contents t (code x i))
  have read (x y : ℕ) : (fee m (code x i) (code y j) : ℤ) = (bias : ℤ) + f x y + g y x :=
    hm _ _ (code_lt x i) (code_lt y j)
  simp only [scalar,Nine.cast_nsum,read,Nine.total_add,Nine.total_const]
  rw [Nine.total_comm (columns d p) (columns d q) (fun x y => g y x)]
  rfl

theorem expense_eq {r : Row} {d : Sheet} {t i j p q : ℕ} {A B : Shape}
    (ha : A.Valid) (hb : B.Valid) (fp : Fits A p) (fq : Fits B q)
    (a : Represents d t A i p) (b : Represents d t B j q) :
    expense r (decode d t i p) (decode d t j q) = A.bill B r := by
  unfold expense
  rw [a,b]
  simp only [Nine.map_total,amount_eq]
  exact pad_bill A B r ha hb fp fq

theorem sweep_sound {r : Row} {d : Sheet} {m t : ℕ}
    (hd : CompleteSheet d t) (hm : MatrixOK r m t)
    (all : ∀ q, q < 16 → batch d m q 0 dim = true) : r.Sound := by
  intro A B ha hb
  obtain ⟨i,hi,left⟩ := hd A ha
  obtain ⟨j,hj,right⟩ := hd B hb
  obtain ⟨p,_,fp⟩ := completion A ha
  obtain ⟨q,hq,fq⟩ := completion B hb
  have bound : (81 * (bias : ℤ)) ≤ scalar d m p q i j := by
    exact_mod_cast lower_bound p (all q hq) hi hj
  rw [scalar_value hm,expense_eq ha hb fp fq (left p) (right q),
    expense_eq hb ha fq fp (right q) (left p)] at bound
  omega

end Erdos917.Sweep

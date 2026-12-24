import TriangleBound

/- Independent statements for the main finite implications. -/
namespace TriangleAudit
open Erdos917 Erdos917.Critical Finset
open scoped Classical
set_option autoImplicit false
variable {V : Type} (G : Critical V) {a b c : V}
variable {U W A B : Finset V}

theorem conditions (h : G.Triangle a b c) :
    G.adj a b ∧ G.adj a c ∧ G.adj b c :=
  h

theorem deletion {x y : V} (h : G.adj x y) :
    ∃ f : V → Fin 5, ∀ {i j}, G.adj i j → f i = f j →
      (i=x ∧ j=y) ∨ (i=y ∧ j=x) :=
  G.delete h

variable [Fintype V]

theorem rank (h : G.Triangle a b c)
    (hu : U ⊆ G.Y a b c) (hw : W ⊆ G.Y b a c) :
    (U.card - (G.touch U a b c).card) * (W.card - (G.touch W b a c).card)
      ≤ G.miss U W :=
  G.rank_touch h hu hw

theorem independent (h : G.Triangle a b c)
    (iu : G.Independent U) (iw : G.Independent W)
    (hu : U ⊆ G.Y a b c) (hw : W ⊆ G.Y b a c) :
    (2 * U.card - (G.X a b c).card) * (2 * W.card - (G.X b a c).card) ≤ G.miss U W :=
  G.rank_rectangle h iu iw hu hw

theorem injection (h : G.Triangle a b c) {r s : V}
    (hr : r ∈ G.Y a b c) (hs : s ∈ G.Y a b c) (e : G.adj r s)
    (ind : G.Independent B) (sub : B ⊆ G.Y b a c) :
    (G.shared B r s).card ≤ (G.X b a c).card - B.card :=
  G.shared_bound h hr hs e ind sub

theorem cost (h : G.Triangle a b c) {r s : V}
    (hr : r ∈ G.Y a b c) (hs : s ∈ G.Y a b c) (e : G.adj r s)
    (ind : G.Independent B) (sub : B ⊆ G.Y b a c) :
    2 * B.card - (G.X b a c).card ≤ G.defect B r + G.defect B s :=
  G.defect_pair h hr hs e ind sub

theorem demands (h : G.Triangle a b c)
    (ind : G.Independent B) (sub : B ⊆ G.Y b a c) {d : ℕ}
    (hd : d = 2*B.card-(G.X b a c).card) (su : U ⊆ G.Y a b c) :
    ∑ r ∈ U, (d - G.defect B r) ≤ (G.touch U a b c).card * d :=
  G.rank_layers h ind sub hd su

theorem prices (h : G.Triangle a b c)
    (ind : G.Independent B) (sub : B ⊆ G.Y b a c) {d : ℕ}
    (hd : d = 2*B.card-(G.X b a c).card) (su : U ⊆ G.Y a b c)
    {L : ℕ} (p q : V → ℕ) (hp : ∀ r ∈ U, p r ≤ L)
    (hq : ∀ w ∈ G.X a b c, q w ≤ L)
    (fit : ∀ r ∈ U, ∀ w ∈ G.X a b c, G.adj r w → p r ≤ q w) :
    ∑ r ∈ U, (d - G.defect B r) * p r ≤ ∑ w ∈ G.X a b c, d * q w :=
  G.weighted_rank h ind sub hd su p q hp hq fit

theorem half (h : G.Triangle a b c)
    (ind : G.Independent B) (sub : B ⊆ G.Y b a c)
    (su : U ⊆ G.Y a b c) (ha : A ⊆ U) (ia : G.Independent A) :
    (2 * U.card - (G.X a b c).card) * (2 * B.card - (G.X b a c).card) +
      2 * G.miss A B ≤ 4 * G.miss U B :=
  G.one_side h ind sub su ha ia

theorem quarter (h : G.Triangle a b c) (su : U ⊆ G.Y a b c) (sw : W ⊆ G.Y b a c) :
    (2 * U.card - (G.X a b c).card) * (2 * W.card - (G.X b a c).card) ≤ 4*G.miss U W :=
  G.quarter h su sw

theorem full (h : G.Triangle a b c) :
    (2*(G.Y a b c).card-(G.X a b c).card)*(2*(G.Y b a c).card-(G.X b a c).card)
      ≤ 4 * G.miss (G.Y a b c) (G.Y b a c) :=
  G.triangle_bound h

theorem signedTerm (h : G.Triangle a b c) :
    let r : ℤ := (G.Y a b c).card
    let s : ℤ := (G.Y b a c).card
    let d := 2*r - ((G.X a b c).card : ℤ)
    let e := 2*s - ((G.X b a c).card : ℤ)
    0 ≤ 1024 * (G.miss (G.Y a b c) (G.Y b a c) : ℤ)
      - 256*d*e + (8*(d+e)-5*(r+s))^2 :=
  G.signed_triangle h

theorem raw (adj : V → V → Prop)
    (sym : ∀ {i j}, adj i j → adj j i)
    (loops : ∀ i, ¬ adj i i)
    (bad : ∀ f : V → Fin 5, ∃ i j, adj i j ∧ f i = f j)
    (del : ∀ {x y}, adj x y → ∃ f : V → Fin 5,
      ∀ {i j}, adj i j → f i = f j → (i=x ∧ j=y) ∨ (i=y ∧ j=x))
    (a b c : V) (ab : adj a b) (ac : adj a c) (bc : adj b c) :
    let X₁ := Finset.univ.filter fun x => x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ ¬adj x a
    let X₂ := Finset.univ.filter fun x => x ≠ b ∧ x ≠ a ∧ x ≠ c ∧ ¬adj x b
    let Y₁ := X₁.filter fun x => adj x b ∧ adj x c
    let Y₂ := X₂.filter fun x => adj x a ∧ adj x c
    (2*Y₁.card-X₁.card) * (2*Y₂.card-X₂.card)
      ≤ 4 * (∑ x ∈ Y₁, (Y₂.filter fun y => ¬adj x y).card) :=
  @Erdos917.direct_bound V _ adj (@sym) loops bad (@del) a b c ab ac bc

end TriangleAudit

#print axioms Erdos917.Bridge.lower
#print axioms Erdos917.Bridge.rows_zero
#print axioms Erdos917.Bridge.cols_zero
#print axioms Erdos917.Bridge.size_lower
#print axioms Erdos917.Bridge.test_zero
#print axioms Erdos917.Bridge.restriction_injective
#print axioms Erdos917.Bridge.rank_bound
#print axioms Erdos917.Critical.Good.common
#print axioms Erdos917.Critical.Good.swap
#print axioms Erdos917.Critical.Good.diff
#print axioms Erdos917.Critical.Good.witness
#print axioms Erdos917.Critical.memY
#print axioms Erdos917.Critical.adjacent_diff
#print axioms Erdos917.Critical.distinct6
#print axioms Erdos917.Critical.witness_set
#print axioms Erdos917.Critical.colored_rectangle
#print axioms Erdos917.Critical.rank_touch
#print axioms Erdos917.Critical.independent_touch
#print axioms Erdos917.Critical.rank_rectangle
#print axioms Erdos917.Critical.private_column
#print axioms Erdos917.Critical.shared_bound
#print axioms Erdos917.Critical.defect_pair
#print axioms Erdos917.Critical.miss_sum
#print axioms Erdos917.Critical.miss_symm
#print axioms Erdos917.Critical.miss_split
#print axioms Erdos917.Critical.rank_layers
#print axioms Erdos917.Critical.layers
#print axioms Erdos917.Critical.weighted_rank
#print axioms Erdos917.Critical.pay_le
#print axioms Erdos917.Critical.receive_le
#print axioms Erdos917.Critical.fit
#print axioms Erdos917.Critical.inside
#print axioms Erdos917.Critical.outside
#print axioms Erdos917.Critical.cost
#print axioms Erdos917.Critical.cost_sum
#print axioms Erdos917.Critical.counted
#print axioms Erdos917.Critical.one_side
#print axioms Erdos917.Critical.palette
#print axioms Erdos917.Critical.Palette.rev
#print axioms Erdos917.Critical.slot_sub
#print axioms Erdos917.Critical.slot_diff
#print axioms Erdos917.Critical.Palette.independent
#print axioms Erdos917.Critical.Palette.rectangle
#print axioms Erdos917.Critical.miss_mono
#print axioms Erdos917.Critical.Palette.sum_slot
#print axioms Erdos917.Critical.Palette.cards
#print axioms Erdos917.Critical.Palette.diagonal
#print axioms Erdos917.Critical.miss_right
#print axioms Erdos917.Critical.miss_square
#print axioms Erdos917.Critical.Palette.off_diagonal
#print axioms Erdos917.Critical.Palette.total
#print axioms Erdos917.Critical.Palette.others
#print axioms Erdos917.Critical.two_left
#print axioms Erdos917.Critical.last_colour
#print axioms Erdos917.Critical.stripe
#print axioms Erdos917.Totals.light
#print axioms Erdos917.Totals.single
#print axioms Erdos917.Totals.double
#print axioms Erdos917.Critical.Palette.balanced
#print axioms Erdos917.Critical.single_large
#print axioms Erdos917.Critical.both_large
#print axioms Erdos917.Critical.quarter
#print axioms Erdos917.Critical.triangle_bound
#print axioms Erdos917.Critical.signed_arithmetic
#print axioms Erdos917.Critical.signed_triangle
#print axioms Erdos917.direct_bound

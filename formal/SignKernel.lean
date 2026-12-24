module

public import Std

/-! The numerical checker. `Sheet` holds columns of identifiers. Each
base-2²² digit addresses one of 6⁴ assignments. One call to `pass` checks
the 16 left completions against a fixed choice of right completion. -/

@[expose] public section
namespace Erdos917.Sweep

abbrev I := Fin 4

structure Sheet where
  core : Nat
  parent : I → Nat
  ordinary : I → Nat
  surplus : I → Nat

def width : Nat := 22
def dim : Nat := 1296
def base : Nat := 1 <<< width
def copies : Nat := ((1 <<< (dim*width)) - 1) / (base - 1)
def high : Nat := 2097152
def bias : Nat := 8192
def guard : Nat := high - 81*bias

def lane (x i : Nat) : Nat := (x >>> (i*width)) % base
def code (x i : Nat) : Nat := (x >>> (i*width)) % 256

/-- All 16 choices, including irrelevant flags on unused slots. -/
def flag (q : Nat) (k : I) : Bool := Nat.testBit q k.val

def contact (d : Sheet) (q : Nat) (k : I) : Nat :=
  if flag q k then d.surplus k else d.ordinary k

/-- Test the low byte of each digit for equality to `t`. The three
disjunctions propagate all eight bits to that digit's bottom bit. -/
def same (v t : Nat) : Nat :=
  let w := v ^^^ (t*copies)
  let w := w ||| (w >>> 4)
  let w := w ||| (w >>> 2)
  let w := w ||| (w >>> 1)
  (w &&& copies) ^^^ copies

def four (f : I → Nat) : Nat := f 0 + f 1 + f 2 + f 3

def multiplicity (d : Sheet) (q t : Nat) : Nat :=
  same d.core t + four (fun k => same (d.parent k) t) +
    four (fun k => same (contact d q k) t)

/-- A 256 by 256 table of fifteen-bit nonnegative costs. The unused
sixteenth bit of each entry is ignored. -/
def slice (m a : Nat) : Nat := (m >>> (4096*a)) % (1 <<< 4096)
def fee (m a b : Nat) : Nat := (slice m a >>> (16*b)) % 32768

def row (d : Sheet) (m q a : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => fee m a n * multiplicity d q n + row d m q a n

/-- A binary lookup tree lets kernel reduction share identical rows. -/
def bank (d : Sheet) (m q start t : Nat) : Nat → Nat
  | 0 => row d m q start 256
  | k+1 => if t < 2^k then bank d m q start t k
           else bank d m q (start + 2^k) (t - 2^k) k

def lookup (d : Sheet) (m q i column : Nat) : Nat :=
  bank d m q 0 (code column i) 8

def nonnegative (x : Nat) : Bool :=
  Nat.beq ((x + guard*copies) &&& (high*copies)) (high*copies)

def both (a b x : Nat) : Bool := nonnegative (x+a) && nonnegative (x+b)
def two (a b c d x : Nat) : Bool := both c d (x+a) && both c d (x+b)
def three (a b c d e f x : Nat) : Bool := two c d e f (x+a) && two c d e f (x+b)
def complete (a b c d e f g h x : Nat) : Bool := three c d e f g h (x+a) && three c d e f g h (x+b)

def pass (d : Sheet) (m q i : Nat) : Bool :=
  let f := lookup d m q i
  complete (f (d.ordinary 0)) (f (d.surplus 0)) (f (d.ordinary 1)) (f (d.surplus 1))
    (f (d.ordinary 2)) (f (d.surplus 2)) (f (d.ordinary 3)) (f (d.surplus 3))
    (f d.core + four (fun k => f (d.parent k)))

def batch (d : Sheet) (m q offset : Nat) : Nat → Bool
  | 0 => true
  | n+1 => pass d m q (offset+n) && batch d m q offset n

end Erdos917.Sweep

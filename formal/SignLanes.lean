module

public import SignKernel
public import FourShape

/-! Correctness of the packed natural-number operations, with explicit carry bounds. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Sweep
open Erdos917.Critical

@[expose] def tail (x i : ℕ) := x >>> (i*width)

theorem base_value : base = 4194304 := by decide
theorem base_pos : 0 < base := by decide
theorem base_pow : base = 2^width := by decide

theorem tail_step (x i : ℕ) : tail x (i+1) = tail x i / base := by
  unfold tail
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,base_pow,
    Nat.div_div_eq_div_mul,add_mul,one_mul,pow_add]

theorem decomposition (x i : ℕ) : tail x i = base * tail x (i+1) + lane x i := by
  rw [tail_step]
  exact (Nat.div_add_mod (tail x i) base).symm

theorem lane_tail (x i : ℕ) : lane x i = tail x i % base := rfl
theorem lane_lt (x i : ℕ) : lane x i < base := Nat.mod_lt _ base_pos

/-- No carry occurs in this sum below the checked digit. -/
theorem lane_add {x y i : ℕ} (hi : i < dim)
    (bound : ∀ j < dim, lane x j + lane y j < base) :
    lane (x+y) i = lane x i + lane y i := by
  have aux (n : ℕ) (hn : n < dim) : tail (x+y) n = tail x n + tail y n := by
    induction n with
    | zero => simp [tail]
    | succ n ih =>
      rw [tail_step,ih (by omega)]
      have eq : tail x n + tail y n =
          base * (tail x (n+1) + tail y (n+1)) + (lane x n + lane y n) := by
        rw [mul_add,add_add_add_comm,← decomposition,← decomposition]
      rw [eq,Nat.mul_add_div base_pos,Nat.div_eq_of_lt (bound n (by omega)),add_zero]
  rw [lane_tail,aux i hi,Nat.add_mod]
  exact Nat.mod_eq_of_lt (bound i hi)

theorem lane_mul {a x i : ℕ} (hi : i < dim) (bound : ∀ j < dim, a * lane x j < base) :
    lane (a*x) i = a * lane x i := by
  have aux (n : ℕ) (hn : n < dim) : tail (a*x) n = a * tail x n := by
    induction n with
    | zero => simp [tail]
    | succ n ih =>
      rw [tail_step,ih (by omega),decomposition x n,mul_add,mul_left_comm a base,
        Nat.mul_add_div base_pos,Nat.div_eq_of_lt (bound n (by omega)),add_zero]
  rw [lane_tail,aux i hi,← Nat.mul_mod_mod]
  exact Nat.mod_eq_of_lt (bound i hi)

@[expose] def repeated : ℕ → ℕ
  | 0 => 0
  | n+1 => base * repeated n + 1

theorem repeated_eq (n : ℕ) : (base-1) * repeated n + 1 = base^n := by
  induction n with
  | zero => simp [repeated]
  | succ n ih =>
    rw [repeated,pow_succ,← ih,base_value]
    ring

theorem copies_eq : copies = repeated dim := by
  unfold copies
  have eq : 1 <<< (dim * width) = base^dim := by
    rw [Nat.shiftLeft_eq,one_mul,base_pow,← pow_mul,mul_comm]
  rw [eq,← repeated_eq,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide : 0 < base-1)]

theorem repeated_lane (n i : ℕ) (hi : i < n) : lane (repeated n) i = 1 := by
  induction i generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [repeated,lane]
      simp [base_value]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have step : tail (repeated (n+1)) 1 = repeated n := by
        rw [tail_step]
        simp only [tail,zero_mul,Nat.shiftRight_zero,repeated]
        rw [Nat.mul_add_div base_pos,Nat.div_eq_of_lt (by decide : 1 < base),add_zero]
      have move : tail (repeated (n+1)) (i+1) = tail (repeated n) i := by
        unfold tail at step ⊢
        rw [add_mul,add_comm (i * width),Nat.shiftRight_add]
        rw [step]
      rw [lane_tail,move,← lane_tail]
      exact ih n (by omega)

theorem copies_one {i : ℕ} (hi : i < dim) : lane copies i = 1 :=
  copies_eq.symm ▸ repeated_lane dim i hi

theorem constant_lane {a i : ℕ} (hi : i < dim) (ha : a < base) : lane (a*copies) i = a := by
  rw [lane_mul hi _ (a := a) (x := copies),copies_one hi,mul_one]
  intro j hj
  rw [copies_one hj,mul_one]
  exact ha

theorem lane_and (x y i : ℕ) : lane (x &&& y) i = lane x i &&& lane y i := by
  unfold lane
  rw [Nat.shiftRight_and_distrib,base_pow,Nat.and_mod_two_pow]

theorem lane_xor (x y i : ℕ) : lane (x ^^^ y) i = lane x i ^^^ lane y i := by
  unfold lane
  rw [Nat.shiftRight_xor_distrib,base_pow,Nat.xor_mod_two_pow]

theorem code_mod (x i : ℕ) : code x i = lane x i % 256 := by
  unfold code lane
  rw [Nat.mod_mod_of_dvd _ (by decide : 256 ∣ base)]

theorem code_lt (x i : ℕ) : code x i < 256 := Nat.mod_lt _ (by decide)

@[expose] def spread (v : ℕ) : ℕ :=
  let w := v ||| (v >>> 4)
  let w := w ||| (w >>> 2)
  w ||| (w >>> 1)

theorem spread_zero (v : ℕ) : spread v % 2 = 0 ↔ v % 256 = 0 := by
  rw [Nat.mod_two_eq_zero_iff_testBit_zero]
  simp only [spread,Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_false_iff]
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not]
  norm_num
  omega

theorem spread_shift (v i : ℕ) : spread v >>> i = spread (v >>> i) := by
  have step (x k : ℕ) : (x ||| (x >>> k)) >>> i = (x >>> i) ||| ((x >>> i) >>> k) := by
    rw [Nat.shiftRight_or_distrib,← Nat.shiftRight_add,← Nat.shiftRight_add,add_comm k i]
  unfold spread
  simp only [step]

theorem same_lane {i t : ℕ} (hi : i < dim) (ht : t < 256) (v : ℕ) :
    lane (same v t) i = if code v i = t then 1 else 0 := by
  let w := v ^^^ (t*copies)
  change lane ((spread w &&& copies) ^^^ copies) i = _
  rw [lane_xor,lane_and,copies_one hi,Nat.and_one_is_mod,lane,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ base),spread_shift]
  have z : spread (w >>> (i*width)) % 2 = 0 ↔ code v i = t := by
    rw [spread_zero]
    change code w i = 0 ↔ _
    unfold w
    rw [code_mod,lane_xor,constant_lane hi (ht.trans (by decide : 256 < base))]
    change (_ ^^^ t) % (2^8) = 0 ↔ _
    rw [Nat.xor_mod_two_pow,Nat.mod_eq_of_lt ht]
    change (lane v i % 256 ^^^ t) = 0 ↔ _
    rw [← code_mod]
    constructor
    · intro h
      have a := congrArg (fun z => z ^^^ t) h
      change (code v i ^^^ t) ^^^ t = 0 ^^^ t at a
      simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using a
    · intro h
      rw [h,Nat.xor_self]
  split
  next eq => rw [z.mpr eq]; rfl
  next ne =>
    have odd : spread (w >>> (i*width)) % 2 = 1 := by omega
    rw [odd]
    rfl

theorem guard_sound {x i : ℕ} (hi : i < dim) (pass : nonnegative x = true)
    (bound : ∀ j < dim, lane x j ≤ 81*32767) : 81*bias ≤ lane x i := by
  have check : (x + guard*copies) &&& (high*copies) = high*copies := Nat.eq_of_beq_eq_true pass
  have eq := congrArg (fun w => lane w i) check
  change lane ((x + guard*copies) &&& (high*copies)) i = lane (high*copies) i at eq
  have gt : guard < base := by decide
  have room (j : ℕ) (hj : j < dim) : lane x j + lane (guard * copies) j < base := by
    rw [constant_lane hj gt]
    exact lt_of_le_of_lt (Nat.add_le_add_right (bound j hj) _) (by decide)
  rw [lane_and,lane_add hi room,constant_lane hi gt,constant_lane hi (by decide : high < base)] at eq
  have le : high ≤ lane x i + guard := eq ▸ Nat.and_le_left
  unfold guard high bias at *
  omega

end Erdos917.Sweep

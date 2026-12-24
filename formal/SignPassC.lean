module

public import SignData

/- Every closed equality is reduced by the kernel on natural numbers. -/

public section
namespace Erdos917.Sweep

set_option maxHeartbeats 80000000

theorem blockC0 : batch sheet matrixC 0 0 dim = true := by decide +kernel
theorem blockC1 : batch sheet matrixC 1 0 dim = true := by decide +kernel
theorem blockC2 : batch sheet matrixC 2 0 dim = true := by decide +kernel
theorem blockC3 : batch sheet matrixC 3 0 dim = true := by decide +kernel
theorem blockC4 : batch sheet matrixC 4 0 dim = true := by decide +kernel
theorem blockC5 : batch sheet matrixC 5 0 dim = true := by decide +kernel
theorem blockC6 : batch sheet matrixC 6 0 dim = true := by decide +kernel
theorem blockC7 : batch sheet matrixC 7 0 dim = true := by decide +kernel
theorem blockC8 : batch sheet matrixC 8 0 dim = true := by decide +kernel
theorem blockC9 : batch sheet matrixC 9 0 dim = true := by decide +kernel
theorem blockC10 : batch sheet matrixC 10 0 dim = true := by decide +kernel
theorem blockC11 : batch sheet matrixC 11 0 dim = true := by decide +kernel
theorem blockC12 : batch sheet matrixC 12 0 dim = true := by decide +kernel
theorem blockC13 : batch sheet matrixC 13 0 dim = true := by decide +kernel
theorem blockC14 : batch sheet matrixC 14 0 dim = true := by decide +kernel
theorem blockC15 : batch sheet matrixC 15 0 dim = true := by decide +kernel

theorem sweepC (q : Nat) (hq : q < 16) : batch sheet matrixC q 0 dim = true := by
  have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact blockC0
  · exact blockC1
  · exact blockC2
  · exact blockC3
  · exact blockC4
  · exact blockC5
  · exact blockC6
  · exact blockC7
  · exact blockC8
  · exact blockC9
  · exact blockC10
  · exact blockC11
  · exact blockC12
  · exact blockC13
  · exact blockC14
  · exact blockC15

end Erdos917.Sweep

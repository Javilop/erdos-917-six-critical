module

public import SignData

/- Every closed equality is reduced by the kernel on natural numbers. -/

public section
namespace Erdos917.Sweep

set_option maxHeartbeats 80000000

theorem blockB0 : batch sheet matrixB 0 0 dim = true := by decide +kernel
theorem blockB1 : batch sheet matrixB 1 0 dim = true := by decide +kernel
theorem blockB2 : batch sheet matrixB 2 0 dim = true := by decide +kernel
theorem blockB3 : batch sheet matrixB 3 0 dim = true := by decide +kernel
theorem blockB4 : batch sheet matrixB 4 0 dim = true := by decide +kernel
theorem blockB5 : batch sheet matrixB 5 0 dim = true := by decide +kernel
theorem blockB6 : batch sheet matrixB 6 0 dim = true := by decide +kernel
theorem blockB7 : batch sheet matrixB 7 0 dim = true := by decide +kernel
theorem blockB8 : batch sheet matrixB 8 0 dim = true := by decide +kernel
theorem blockB9 : batch sheet matrixB 9 0 dim = true := by decide +kernel
theorem blockB10 : batch sheet matrixB 10 0 dim = true := by decide +kernel
theorem blockB11 : batch sheet matrixB 11 0 dim = true := by decide +kernel
theorem blockB12 : batch sheet matrixB 12 0 dim = true := by decide +kernel
theorem blockB13 : batch sheet matrixB 13 0 dim = true := by decide +kernel
theorem blockB14 : batch sheet matrixB 14 0 dim = true := by decide +kernel
theorem blockB15 : batch sheet matrixB 15 0 dim = true := by decide +kernel

theorem sweepB (q : Nat) (hq : q < 16) : batch sheet matrixB q 0 dim = true := by
  have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact blockB0
  · exact blockB1
  · exact blockB2
  · exact blockB3
  · exact blockB4
  · exact blockB5
  · exact blockB6
  · exact blockB7
  · exact blockB8
  · exact blockB9
  · exact blockB10
  · exact blockB11
  · exact blockB12
  · exact blockB13
  · exact blockB14
  · exact blockB15

end Erdos917.Sweep

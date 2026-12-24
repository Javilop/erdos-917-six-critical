module

public import SignGraph

/-! Reject changes in the numerical inputs and distinguish the exact sign threshold. -/

public section
namespace Erdos917.Sweep.Tests

set_option maxHeartbeats 80000000

/-- At identifier 1 the two rows have different nonzero self-charges. -/
theorem wrong_row : entry .C matrixB inventory 1 1 = false := by decide +kernel

/-- Flip the least bit of the fee at (1,1) and at (4,5), respectively. -/
theorem change_B : entry .B (matrixB ^^^ (1 <<< 4112)) inventory 1 1 = false := by decide +kernel

theorem change_C : entry .C (matrixC ^^^ (1 <<< 16464)) inventory 4 5 = false := by decide +kernel

/-- Header 9 uses parent token 3, ordinary token 4 and spare token 5. -/
theorem erase_parent :
    checkHeader { sheet with parent := fun _ => 0 } inventory 9 = false := by decide +kernel

theorem replace_spare :
    checkHeader { sheet with surplus := sheet.ordinary } inventory 9 = false := by decide +kernel

theorem change_pivot :
    checkHeader sheet (inventory ^^^ (1 <<< (40*3+24))) 9 = false := by decide +kernel

/-- Zero is allowed, but a shortfall of one in even a single digit fails. -/
theorem exact_threshold :
    nonnegative (81*bias*copies) = true := by decide +kernel

theorem bad_first :
    nonnegative (81*bias*copies - 1) = false := by decide +kernel

theorem bad_last :
    nonnegative (81*bias*copies - (1 <<< ((dim-1)*width))) = false := by decide +kernel

theorem zero_prices : pass sheet 0 0 7 = false := by decide +kernel

end Erdos917.Sweep.Tests

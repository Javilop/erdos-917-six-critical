module

public import SignHeaders

/-! Kernel verification of all header records. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Sweep
open Erdos917.Critical

set_option maxHeartbeats 80000000

theorem headAt0 : ranged (checkHeader sheet inventory) 0 216 = true := by decide +kernel
theorem headAt216 : ranged (checkHeader sheet inventory) 216 216 = true := by decide +kernel
theorem headAt432 : ranged (checkHeader sheet inventory) 432 216 = true := by decide +kernel
theorem headAt648 : ranged (checkHeader sheet inventory) 648 216 = true := by decide +kernel
theorem headAt864 : ranged (checkHeader sheet inventory) 864 216 = true := by decide +kernel
theorem headAt1080 : ranged (checkHeader sheet inventory) 1080 216 = true := by decide +kernel

theorem headAt_covers : Covers (checkHeader sheet inventory) 0 1296 :=
  covers headAt0
    |>.join (covers headAt216)
    |>.join (covers headAt432)
    |>.join (covers headAt648)
    |>.join (covers headAt864)
    |>.join (covers headAt1080)

end Erdos917.Sweep

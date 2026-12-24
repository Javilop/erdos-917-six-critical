module

public import SignMatrix

/-! Entry certificates for row C. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Sweep
open Erdos917.Critical

set_option maxHeartbeats 80000000

theorem lineC0 : ranged (tableLine .C matrixC inventory) 0 16 = true := by decide +kernel
theorem lineC16 : ranged (tableLine .C matrixC inventory) 16 16 = true := by decide +kernel
theorem lineC32 : ranged (tableLine .C matrixC inventory) 32 16 = true := by decide +kernel
theorem lineC48 : ranged (tableLine .C matrixC inventory) 48 16 = true := by decide +kernel
theorem lineC64 : ranged (tableLine .C matrixC inventory) 64 16 = true := by decide +kernel
theorem lineC80 : ranged (tableLine .C matrixC inventory) 80 16 = true := by decide +kernel
theorem lineC96 : ranged (tableLine .C matrixC inventory) 96 16 = true := by decide +kernel
theorem lineC112 : ranged (tableLine .C matrixC inventory) 112 16 = true := by decide +kernel
theorem lineC128 : ranged (tableLine .C matrixC inventory) 128 16 = true := by decide +kernel
theorem lineC144 : ranged (tableLine .C matrixC inventory) 144 16 = true := by decide +kernel
theorem lineC160 : ranged (tableLine .C matrixC inventory) 160 16 = true := by decide +kernel
theorem lineC176 : ranged (tableLine .C matrixC inventory) 176 16 = true := by decide +kernel
theorem lineC192 : ranged (tableLine .C matrixC inventory) 192 16 = true := by decide +kernel
theorem lineC208 : ranged (tableLine .C matrixC inventory) 208 16 = true := by decide +kernel
theorem lineC224 : ranged (tableLine .C matrixC inventory) 224 16 = true := by decide +kernel
theorem lineC240 : ranged (tableLine .C matrixC inventory) 240 16 = true := by decide +kernel

theorem lineC_covers : Covers (tableLine .C matrixC inventory) 0 256 :=
  covers lineC0
    |>.join (covers lineC16)
    |>.join (covers lineC32)
    |>.join (covers lineC48)
    |>.join (covers lineC64)
    |>.join (covers lineC80)
    |>.join (covers lineC96)
    |>.join (covers lineC112)
    |>.join (covers lineC128)
    |>.join (covers lineC144)
    |>.join (covers lineC160)
    |>.join (covers lineC176)
    |>.join (covers lineC192)
    |>.join (covers lineC208)
    |>.join (covers lineC224)
    |>.join (covers lineC240)

theorem matrixC_ok : MatrixOK .C matrixC inventory := matrix_ok lineC_covers

end Erdos917.Sweep

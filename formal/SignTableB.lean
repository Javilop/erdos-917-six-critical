module

public import SignMatrix

/-! Entry certificates for row B. -/

public section
noncomputable section
open Finset
open scoped Classical
namespace Erdos917.Sweep
open Erdos917.Critical

set_option maxHeartbeats 80000000

theorem lineB0 : ranged (tableLine .B matrixB inventory) 0 16 = true := by decide +kernel
theorem lineB16 : ranged (tableLine .B matrixB inventory) 16 16 = true := by decide +kernel
theorem lineB32 : ranged (tableLine .B matrixB inventory) 32 16 = true := by decide +kernel
theorem lineB48 : ranged (tableLine .B matrixB inventory) 48 16 = true := by decide +kernel
theorem lineB64 : ranged (tableLine .B matrixB inventory) 64 16 = true := by decide +kernel
theorem lineB80 : ranged (tableLine .B matrixB inventory) 80 16 = true := by decide +kernel
theorem lineB96 : ranged (tableLine .B matrixB inventory) 96 16 = true := by decide +kernel
theorem lineB112 : ranged (tableLine .B matrixB inventory) 112 16 = true := by decide +kernel
theorem lineB128 : ranged (tableLine .B matrixB inventory) 128 16 = true := by decide +kernel
theorem lineB144 : ranged (tableLine .B matrixB inventory) 144 16 = true := by decide +kernel
theorem lineB160 : ranged (tableLine .B matrixB inventory) 160 16 = true := by decide +kernel
theorem lineB176 : ranged (tableLine .B matrixB inventory) 176 16 = true := by decide +kernel
theorem lineB192 : ranged (tableLine .B matrixB inventory) 192 16 = true := by decide +kernel
theorem lineB208 : ranged (tableLine .B matrixB inventory) 208 16 = true := by decide +kernel
theorem lineB224 : ranged (tableLine .B matrixB inventory) 224 16 = true := by decide +kernel
theorem lineB240 : ranged (tableLine .B matrixB inventory) 240 16 = true := by decide +kernel

theorem lineB_covers : Covers (tableLine .B matrixB inventory) 0 256 :=
  covers lineB0
    |>.join (covers lineB16)
    |>.join (covers lineB32)
    |>.join (covers lineB48)
    |>.join (covers lineB64)
    |>.join (covers lineB80)
    |>.join (covers lineB96)
    |>.join (covers lineB112)
    |>.join (covers lineB128)
    |>.join (covers lineB144)
    |>.join (covers lineB160)
    |>.join (covers lineB176)
    |>.join (covers lineB192)
    |>.join (covers lineB208)
    |>.join (covers lineB224)
    |>.join (covers lineB240)

theorem matrixB_ok : MatrixOK .B matrixB inventory := matrix_ok lineB_covers

end Erdos917.Sweep

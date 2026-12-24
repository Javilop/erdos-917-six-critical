module

public import SignCoverage
public import SignCatalogue
public import SignPassB
public import SignPassC
public import SignTableB
public import SignTableC

/-! Discharge the finite check without graph hypotheses. -/

public section
namespace Erdos917.Critical
open Erdos917.Sweep

theorem Row.sound (r : Row) : r.Sound := by
  have hd : CompleteSheet sheet inventory := complete_sheet headAt_covers
  cases r
  · exact sweep_sound hd matrixB_ok sweepB
  · exact sweep_sound hd matrixC_ok sweepC

end Erdos917.Critical

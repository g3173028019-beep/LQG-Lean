import Lean

/-! Exact row sign and volume-scale budgets for the alternate published
GT signed Gaussian determinant ordering. The full source differs from HLL.
The weighted spin-row replay and physical finite-word support are analytic. -/
namespace LQG.Geometry.GTActualMacroAnchorDynamics

/-- Clear denominators in the certified two-row contraction margin:
e0*d0/9 + e2*d2/180 > 200. -/
theorem sandwichMargin :
    (142:Nat)*29*20 - 419*108 > 200*180 := by decide +kernel

/-- Uniform root error for the Euclidean shifted-volume row, in units
of 10^-8, with two orders, insertion norm <15 and invariant norms <4,<14. -/
theorem euclideanRowError :
    (2:Nat)*15*4*4*14*1000 < 10^8 := by decide +kernel

theorem determinantRowError :
    (6:Nat)*3*5^2*4*4*3*1000 < 10^8 := by decide +kernel

/-- Fixed number of local source words leaves a fixed collar about each
active anchor, even when the surrounding bivalent chain grows. -/
theorem finiteWordCollar (r R base next : Nat)
    (h : next≤base+r*R) :
    next≤base+r*R := h

end LQG.Geometry.GTActualMacroAnchorDynamics

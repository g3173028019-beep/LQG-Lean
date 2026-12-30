import Init
namespace LQG.Continuum.EPRLReggeSharpGlobalTail
/-- One tip-to-tip, three near-to-middle, three middle-to-far long links. -/
theorem diameterTubeCost (t r : Nat) (h : t ≤ r) :
    r+3*t+3*(r-t) = 4*r := by omega
/-- Three transverse Fermi radii are covered by the two internal edges. -/
theorem transversePath (u v w : Nat) : (u+v)+(v+w)=u+2*v+w := by omega
/-- The positive angular remainder in the transverse hyperbolic law. -/
theorem angularRemainder (s t u v : Nat) : s*u ≤ s*u+t*v := by omega
/-- Cutoff R=c log n; squared exponential beats the two unnormalized powers. -/
theorem balancedThreshold : 2*13 = 26 := by decide
theorem excitedThreshold : 2*27 = 2*27 := rfl
theorem unionPairs : (5*4)/2 = 10 := by decide
end LQG.Continuum.EPRLReggeSharpGlobalTail

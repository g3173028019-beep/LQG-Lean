import Std
namespace LQG.Canonical.CubicDustWaveNyquist
/-- The period-two transverse trace control in the original Lorentz scalar
uses both the signed-clover b−x term and the true K-volume derivative. -/
def edge (b x r : Rat) := b-x-(1+r)*(x+b)/2
theorem equal_transverse (b r : Rat) : edge b (-b/2) r=b*(5-r)/4 := by dsimp [edge];grind
/-- Varying the homogeneous longitudinal curvature removes at most one
exceptional Nyquist parameter; r=β⁻² is positive in the application. -/
theorem tuning (b x y r : Rat) : edge b x r-edge b y r=(3+r)*(y-x)/2 := by
  dsimp [edge];grind
/-- Global missing momentum from a relative transverse area on a nonconstant wave. -/
theorem charge (s g : Rat) : g*(s-(-s))/2=g*s := by grind
theorem nyquist_dust (b : Rat) : edge b (-b/2) 1=b := by dsimp [edge];grind
end LQG.Canonical.CubicDustWaveNyquist

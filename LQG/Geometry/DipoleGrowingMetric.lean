import LQG.Geometry.DipoleGluingProbability
namespace LQG.Geometry.DipoleGrowingMetric
open Lean.Grind LQG.Geometry.DipoleGluingProbability
variable {R:Type} [CommRing R]
def mixGen (t:R):R:=108*t*(t+1)*(t^2+4*t+1)
def mixSum (j:R):R:=3*j*(j+1)*(j+2)^2*(j+3)*(j+4)*(3*j^2+12*j+13)
theorem extract (j:R):
 108*(rise8 j+5*rise8 (j-1)+5*rise8 (j-2)+rise8 (j-3))=144*mixSum j := by
 dsimp [rise8,mixSum];grind

/-- The growing shape mismatch in the true antisymmetric double-tensor
ladder is not the 28/45 quarter-period result for the fixed-area vector F. -/
theorem two_limits :
 9*genN (1:R)=2*(genD 1+mixGen 1) ∧
 27*genN (1:R)=14*(3*genD 1-mixGen 1) := by
 dsimp [genN,genD,mixGen];constructor <;> grind
theorem minus_factor (j:R):
 dsum j+mixSum j =
  14*j*(j+1)^2*(j+2)^2*(j+3)^2*(j+4) := by
 dsimp [dsum,mixSum];grind

#print axioms extract
#print axioms two_limits
end LQG.Geometry.DipoleGrowingMetric

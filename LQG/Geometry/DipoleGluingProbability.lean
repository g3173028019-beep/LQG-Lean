import Std
namespace LQG.Geometry.DipoleGluingProbability
open Lean.Grind
variable {R:Type} [CommRing R]

def nsum (j:R):R:=j*(j-1)*(j+1)*(j+2)*(j+3)*(j^3+11*j^2+36*j+38)
def dsum (j:R):R:=j*(j+1)*(j+2)^2*(j+3)*(j+4)*(5*j^2+20*j+3)

/-- The two numerator polynomials of the true spin-network probability
generating functions (the common denominator is (1-t)^9). -/
def genN (t:R):R:=8*t^2*(t+1)*(27+2*t-t^2)
def genD (t:R):R:=36*t*(t+1)*(t^2+8*t+1)
theorem limiting_fraction : 45*genN (1:R) = 28*genD 1 := by
 dsimp [genN,genD]; grind

/-- (S+1)^2-k^2 in the physical integer recoupling variables m=2k,
x=S-k. Denominators are cleared. -/
theorem polar_factor (m x:R):(2*x+m+2)^2-m^2=4*(x+1)*(x+m+1) := by grind

/-- Finite polynomial extraction from the ninth-order generating poles. -/
def rise8 (x:R):R:=x*(x+1)*(x+2)*(x+3)*(x+4)*(x+5)*(x+6)*(x+7)
theorem numerator_extract (j:R):
  216*rise8 (j-1)+232*rise8 (j-2)+8*rise8 (j-3)-8*rise8 (j-4)=
  448*nsum j := by dsimp [rise8,nsum];grind
theorem denominator_extract (j:R):
  36*(rise8 j+9*rise8 (j-1)+9*rise8 (j-2)+rise8 (j-3))=144*dsum j := by
 dsimp [rise8,dsum];grind

#print axioms polar_factor
#print axioms denominator_extract
end LQG.Geometry.DipoleGluingProbability

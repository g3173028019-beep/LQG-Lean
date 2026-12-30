import Lean
/-!
Finite exact marginal of a single true spin-two special-loop endpoint
in its normalized Hamiltonian angular mode. This controls absolute
(un-normalized by old spin) area transport, distinct from static
macroscopic metric concentration.
-/
namespace LQG.Geometry.ALMDustFiniteClockAreaLaw
open Lean.Grind

def levels : List Int := [-2,-1,0,1,2]
def weight20 (m : Int) : Int := 6-m^2

theorem endpointDistribution :
    levels.map weight20=[2,5,6,5,2] ∧
    (levels.map weight20).sum=20 ∧
    (levels.map (fun m => m*weight20 m)).sum=0 ∧
    (levels.map (fun m => m^2*weight20 m)).sum=26 := by decide +kernel

theorem endpointFourier (c : Rat) :
    (6+10*c+4*(2*c^2-1))/20 = (1+5*c+4*c^2)/10 ∧
    1-(1+5*c+4*c^2)/10=(1-c)*(4*c+9)/10 := by
  constructor <;> grind

/-- Distinct wedge endpoints count twice, independently of the
ordering or which wedges dominate a long word. -/
theorem starsCountTwice {R : Type} [CommRing R] (a b c d e f : R) :
    (a+b+c)+(a+d+e)+(b+d+f)+(c+e+f)=2*(a+b+c+d+e+f) := by grind

theorem oneLargePort (a b c d n : Nat) (h : a+b+c+d=2*n) :
    n≤2*a ∨ n≤2*b ∨ n≤2*c ∨ n≤2*d := by omega

/-- Coordinate increments add on a fixed loop word. For independent
centered marks the squared displacement is the sum of individual
squares in expectation; the mixed correction is displayed explicitly. -/
theorem twoMarks {R : Type} [CommRing R] (x y : R) :
    (x+y)^2-x^2-y^2=2*x*y := by grind

theorem squareRootDifference {R : Type} [CommRing R] (A B j s2 js : R)
    (hA : A^2=j*(j+1)+2*js+s2) (hB : B^2=j*(j+1)) :
    (A-B)*(A+B)=2*js+s2 := by grind

end LQG.Geometry.ALMDustFiniteClockAreaLaw

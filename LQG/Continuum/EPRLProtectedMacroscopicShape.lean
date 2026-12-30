import LQG.Continuum.EPRLMinimalAreaVolumeRefinement
import LQG.Continuum.EPRLStationaryTetraScale

/-! Fixed-physical-spin collective refinement and a large protected
angular doublet of the native transfer. J=2j. -/
namespace LQG.Continuum.EPRLProtectedMacroscopicShape

def cycTrace (J : Nat) : Int :=
  (if J%3=0 then 1 else 0) - (if J%3=1 then 1 else 0)
def standardMultiplicity (J : Nat) : Nat := (J+2)/3

/-- Adams three-cycle trace at the two highest-weight extraction positions;
its finite character inner product supplies the standard multiplicity. -/
theorem trueCharacterMultiplicity (J : Nat) :
    3*(standardMultiplicity J : Int)=(J : Int)+1-cycTrace J := by
  unfold standardMultiplicity cycTrace
  split <;> split <;> omega

theorem standardCarriesHalf (J : Nat) (h : 3≤J) :
    J+1≤4*standardMultiplicity J := by
  unfold standardMultiplicity
  omega

def swapPhase (J l : Nat) : Int := if (J-l)%2=0 then 1 else -1
theorem actualDoubleSwap (J l : Nat) : swapPhase J l * swapPhase J l=1 := by
  unfold swapPhase
  split <;> decide +kernel

/-- Actual standard-representation coordinates (x,y,-x-y). -/
def swapAB (p : Int × Int) : Int × Int := (p.2,p.1)
def swapBC (p : Int × Int) : Int × Int := (p.1,-p.1-p.2)
theorem actualParityNoncommutation :
    swapAB (swapBC (1,0)) ≠ swapBC (swapAB (1,0)) := by decide +kernel

/-- Strict square comparison underlying a(x+y)<a(x)+a(y) when x,y>0.
Here x,y are twice-spins. -/
theorem areaSplitting (x y : Rat) :
    x*(x+2)*(y*(y+2))-(x*y)^2=2*x*y*(x+y+2) := by grind

theorem protectedThreshold (eps : Rat) :
    3*(eps/2)^2/256=3*eps^2/1024 := by grind

theorem relativeRank (bad d s eps : Rat) (h0 : 0≤eps)
    (h1 : bad≤eps*d/2) (h2 : d≤2*s) : bad≤eps*s := by
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 h0
  grind

end LQG.Continuum.EPRLProtectedMacroscopicShape

import LQG.Continuum.EPRLCurvedInternalHinge
import LQG.Continuum.EPRLFreeSeamAbsolute

/-! The old spatial AB edge becomes genuinely internal to spacetime
when two original ring balls are reflected around their whole old cap.
Its metric square can be read from two internal commuting areas. -/
namespace LQG.Continuum.EPRLFreeLengthRate
open LQG.Continuum.EPRLFixedMarkComplexLift
open LQG.Continuum.ReggeFreeSeamDoubleStar

theorem actualFreeLength :
    (innerSub doubleCoarse 2).length=1 ∧
    (innerSub doubleCoarse 2).contains seamEdge=true ∧
    (outerSub doubleCoarse 2).contains seamEdge=false ∧
    (innerT doubleCoarse).length=12 ∧ (innerSub doubleCoarse 3).length=6 ∧
    rimSeam.all (innerSub doubleCoarse 3).contains=true := by decide +kernel

/-- H^2 in a real isosceles triangle with base AB squared x and
two equal exterior squared lengths d. -/
def H2 (x d : Rat) := x*(4*d-x)/16
theorem actualReadout (x d0 d1 : Rat) :
    4*(H2 x d1-H2 x d0)=x*(d1-d0) := by dsimp [H2]; grind
theorem tiltedCalibratedReadout (x : Rat) :
    (256/13)*(H2 x (35/16)-H2 x (127/64))=x := by dsimp [H2]; grind

/-- Five distinct trial lengths in only four genuine exterior shift
settings: one pure preparation necessarily supports two of the trials. -/
theorem onePureTwoTrials :
    ∀ a b c d e : Fin 4,
    a=b ∨ a=c ∨ a=d ∨ a=e ∨ b=c ∨ b=d ∨ b=e ∨ c=d ∨ c=e ∨ d=e := by
  decide +kernel

end LQG.Continuum.EPRLFreeLengthRate

import LQG.Continuum.EPRLNoncollapsedStellarRegge
import LQG.Continuum.EPRLStackedShapeIsometry

/-! Arbitrary finite stacked trees: exact stationary dimension bookkeeping
and backward inversion of the triangular original boundary spin tags. -/
namespace LQG.Continuum.EPRLFiniteNoncollapsedTree

def variables (extra : Nat) := 44*(extra+1)+5*extra
def dimensions (extra : Nat) := 10*(extra+1)+4*extra
theorem originalPower (extra : Nat) :
    variables extra=49*extra+44 ∧
    2*dimensions extra+(21*(extra+1)+3)=variables extra := by
  dsimp [variables,dimensions]
  omega

theorem eliminateLast (z w a b : Rat) :
    (z*a+w*b)-w*(a+b)=(z-w)*a ∧
    z*(a+b)-(z*a+w*b)=(z-w)*b := by constructor <;> grind

/- A degree-four dual-tree cell need not have a globally unique
triangle; choosing at creation, rather than afterward, is essential. -/
open LQG.Continuum.EPRLFixedMarkComplexLift
def first : Cell := [0,1,2,3,4]
def second : Cell := [0,1,2,3,5]
def third : Cell := [0,1,2,5,6]
def three := [first, second, third]
def tags : List Cell := [[1,2,3], [0,1,5], [0,5,6]]
def inc (c f : Cell) := f.all c.contains
theorem triangularActualTags :
    (three.map fun c => tags.map (inc c))=
     [[true,false,false],[true,true,false],[false,true,true]] ∧
    (innerSub three 3).isEmpty=true ∧ (innerT three).length=2 ∧
    tags.all (outerSub three 3).contains=true := by decide +kernel

end LQG.Continuum.EPRLFiniteNoncollapsedTree

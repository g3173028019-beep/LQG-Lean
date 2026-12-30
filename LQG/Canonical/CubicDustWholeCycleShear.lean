import Std

namespace LQG.Canonical.CubicDustWholeCycleShear

def f (A y : Rat) : Rat := y*(1-A*y)
def g (y : Rat) : Rat := y*(1-y)
def le (A y : Rat) : Rat := 4+4*y-7*A*y^2

/-- The inner lower-turn ODE uses decreasing b.  Conjugating the
angular perturbation by sin b yields this strict positive potential.
All denominators have been cleared; no sign conclusion was fed in. -/
theorem innerPositive (A y : Rat) :
    2*f A y*(1-2*y)*(2-A*y)
      +4*g y*(-A*f A y-(2-A*y)*(1-2*A*y))
      +2*g y*(-2+7*A*y)*(2-A*y)+f A y*le A y
      +2*(f A y)^2+8*f A y*(1-y)*(1-2*A*y)
    = y^2*(14*(A-1)+13*(1-A*y)+7*(1-A*y)^2) := by
  unfold f g le
  grind

/-- High-branch infinity of the rescaled dust bounce: the
subordinate angular solution is order (b₀-b)^(7/2). -/
theorem innerHighIndices (r : Rat) :
    4*r*(r-3)-7=(2*r-7)*(2*r+1) := by grind

/-- Going out of the inner bounce on the ordinary branch, the angular
solutions have powers 1,4. Only the first preserves the final shape. -/
theorem innerLowIndices (r : Rat) :
    r*(r-5)+4=(r-1)*(r-4) := by grind

/-- In the small-angle expanding Λ collar a=exp(−3 Δlog X).
Its limiting projection keeps z-d/3, not z alone for general data. -/
def ordinary (a z d : Rat) : Rat × Rat := (z-(1-a)*d/3,a*d)

theorem ordinaryComposition (a b z d : Rat) :
    (ordinary b (ordinary a z d).1 (ordinary a z d).2).1 =
    (ordinary (a*b) z d).1 ∧
    (ordinary b (ordinary a z d).1 (ordinary a z d).2).2 =
    (ordinary (a*b) z d).2 := by
  simp only [ordinary]
  constructor <;> grind

/-- Image vector (1,0) pairs nontrivially with the incoming linear
functional; this rules out a large nilpotent one-pass transient. -/
theorem frozenOverlap : (ordinary 0 1 0).1 = 1 := by decide +kernel

/-- Finite exact trace/determinant relationship used only after one
has a positive trace coefficient for the true monodromy. -/
theorem monodromyCharacteristic (a b c d r : Rat) :
    (r-a)*(r-d)-b*c=r^2-(a+d)*r+(a*d-b*c) := by grind

end LQG.Canonical.CubicDustWholeCycleShear

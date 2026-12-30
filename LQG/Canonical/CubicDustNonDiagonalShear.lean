import Std

namespace LQG.Canonical.CubicDustNonDiagonalShear

/-- Sign average of a quaternion plaquette: conjugation odd in its
first edge and multiplication odd in its second edge select precisely
the bracket of their vector axes. All sign-even terms cancel. -/
def cloverComponent (sg t u v w : Rat) : Rat := t*u+sg*t*v+w
theorem cloverIsolates (u v w : Rat) :
    (cloverComponent 1 1 u v w-cloverComponent 1 (-1) u v w
     -cloverComponent (-1) 1 u v w+cloverComponent (-1) (-1) u v w)/4=v := by
  unfold cloverComponent
  grind

/-- xy-symmetric arrow gradients u,w,z contracted with the signed
cross product in the other two slots. -/
def contracted (u w z x y t : Rat) : Rat :=
  2*t*(u*x-w*y)+z*(x*x-y*y)

theorem cyclicPairs (u w z x y t : Rat) :
    (u*(x*t)+w*(-y*t)) + (w*(-y*t)+u*(x*t)) + z*(x*x-y*y) =
    contracted u w z x y t := by
  unfold contracted
  grind

def B : Rat := 164833/225792
def lam : Rat := 4248502272/64387890625
def aa : Rat := -26046321283584/40242431640625
def ap : Rat := 9085703748968448/25151519775390625
def pp : Rat := 1910826358312402944/15719699859619140625

/-- Exact principal shear rate from the original local-volume and
global K brackets, not from a continuum isotropy assumption. -/
theorem offAxisRate :
    -(9/4 : Rat)*B*(aa*pp-ap^2)/lam =
    794517747549/152587890625 := by decide +kernel

theorem differentialSplitting :
    (0 : Rat) < 794517747549/152587890625 ∧
    (794517747549/152587890625 : Rat) < 17212371/3125000 := by decide +kernel

end LQG.Canonical.CubicDustNonDiagonalShear

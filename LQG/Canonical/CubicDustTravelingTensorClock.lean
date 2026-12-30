import Std

namespace LQG.Canonical.CubicDustTravelingTensorClock

def gt : Nat := 25801464589152457941867443
def gtd : Nat := 28323348480000000000000000
def gu : Nat := 42131694689274328217009619643451356657867
def gud : Nat := 334255028799799296000000000000000000000000
def bt : Nat := 11504271833285343341695349
def btd : Nat := 4046192640000000000000000
def bu : Nat := 1887438338830036519156310328045892043516461
def bud : Nat := 4011060345597591552000000000000000000000000

/-- The two scalar physical squared-rate roots at the nonzero
three-layer momentum are real and positive for both actual clocks. -/
theorem scalarNonresonance :
    4*gu*gtd^2 < gt^2*gud ∧ 4*bu*btd^2 < bt^2*bud := by decide

def tv : Nat := 2755324966242745271093233
def td : Nat := 1327656960000000000000000
def uabs : Nat := 73236268003420386831152970925734862185155059
def ud : Nat := 3609954311037832396800000000000000000000000

/-- At -3 the characteristic has negative sign, and at -4 positive;
hence 3 < physical oscillator frequency squared / lambda < 4. -/
theorem tensorFrequency :
    (9*td + 3*tv)*ud < uabs*td ∧ uabs*td < (16*td + 4*tv)*ud := by decide

theorem nonsquareResidue : ∀ j : Fin 37, j.val*j.val%37≠23 := by decide

/-- The difference between the two translated, symmetrized plane
correlators is a sum of observable squared contrasts, not a choice
of phase on one classical wave packet. -/
theorem threeReadoutContrast (a b c : Rat) :
    2*(a^2+b^2+c^2-(a*b+b*c+c*a)) =
      (a-b)^2+(b-c)^2+(c-a)^2 := by grind

end LQG.Canonical.CubicDustTravelingTensorClock

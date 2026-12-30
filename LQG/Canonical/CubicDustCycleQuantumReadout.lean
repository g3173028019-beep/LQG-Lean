import Std

namespace LQG.Canonical.CubicDustCycleQuantumReadout

structure Axis where
  x : Rat
  y : Rat
  z : Rat

def inner (u v : Axis) : Rat := u.x*v.x + u.y*v.y + u.z*v.z

def xy : Axis := ⟨1,-1,0⟩
def zz : Axis := ⟨1,1,-2⟩

/-- Two actual independent marked-area combinations. Their unit versions
are obtained by dividing by the square roots of 2 and 6. -/
theorem materialAxes :
    inner xy xy = 2 ∧ inner zz zz = 6 ∧ inner xy zz = 0 := by
  decide +kernel

/-- Whole-cycle transfer from raw angle variations to section coordinates.
d=z+W/U. Only the off-diagonal entry probes unequal-time shape brackets. -/
def observed (a b U z d : Rat) : Rat := a*z+b*(U*(d-z))

theorem bracketDerivative (a b U z d h : Rat) :
    observed a b U z (d+h) - observed a b U z d = b*U*h := by
  unfold observed
  grind

/-- X_s^3=s, epsilon=s^2. Clearing the square root in the physical
Poisson normalization, before inserting the divergent transfer entry. -/
theorem sectionSquare (s : Rat) :
    (s^2)^2*(s^2+s^3) = s^6*(1+s) := by grind

theorem regularizedRetardedEntry (s u : Rat) :
    s^4*(s*u) = s^5*u := by grind

/-- The matched return has rank one but a genuinely nonzero off-diagonal
entry; it is not enough to know that its trace is large. -/
def frozen (K z d : Rat) : Rat := K*(z-d/3)

theorem unequalClockFrozen (K z d h : Rat) :
    3*(frozen K z (d+h)-frozen K z d) = -(K*h) := by
  unfold frozen
  grind

/-- After taking two independent canonical planes the return readout
concentration uses the product, including for entangled inputs. -/
theorem jointCoefficient (wideA wideB k : Rat) :
    (wideA*k)*(wideB*k)=(wideA*wideB)*k^2 := by grind

end LQG.Canonical.CubicDustCycleQuantumReadout

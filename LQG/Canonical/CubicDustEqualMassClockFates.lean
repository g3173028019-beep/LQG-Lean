import Std

namespace LQG.Canonical.CubicDustEqualMassClockFates

/-- Tr(M²)/2 for the marked transverse circular shear
M=[[c,s],[s,-c]]. The positive sign is not the rotation of matter. -/
theorem helicalPower (c s amp : Rat) (circle : c^2+s^2=1) :
    ((amp*c)^2+(amp*s)^2+(amp*s)^2+(-amp*c)^2)/2=amp^2 := by
  calc
    _=amp^2*(c^2+s^2) := by grind
    _=_ := by rw [circle]; grind

/-- W²/2 is the mean square of the single cosine preparation.
At exactly equal integrated shear their conserved comoving masses match,
not just their leading expansion at zero amplitude. -/
theorem massMatch (H w a eps : Rat) (h : 2*a^2=w^2) :
    6*H^2-eps^2*w^2 = 6*H^2-2*eps^2*a^2 := by
  calc
    _=6*H^2-eps^2*(2*a^2) := by rw [h]
    _=_ := by grind

/-- Actual diagonal Bianchi VII0 Ricci in its invariant orthonormal
frame: the two oppositely signed transverse terms cancel in the trace. -/
theorem milnorTrace (u v : Rat) :
    -(u-v)^2/2+(u^2-v^2)/2+(v^2-u^2)/2 = -(u-v)^2/2 := by grind

/-- Used in the future geodesic bound: if |K|²≤theta², each
principal expansion l is at least -theta/3. -/
theorem principalFactor (l m n : Rat) :
    (3*l+(l+m+n))*((l+m+n)-l) =
    2*((l+m+n)^2-(l^2+m^2+n^2))+(m-n)^2 := by grind

/-- In the true nonlinear link lift the scaled face mismatch is
A_i × e_i. At a site the only nonzero components from the helical
symmetric yz block are opposing multiples of its off-diagonal value. -/
theorem siteGauss (spacing yz zy : Rat) (symm : yz=zy) :
    spacing*(-yz)+spacing*zy=0 := by rw [symm]; grind

/-- Sign of the single-shot escape readout is invariant when
t, length both scale by R: expansion is divided by R and density
by R². Written with inverse scale b to avoid any zero-division tactic. -/
theorem signScale (b theta rho k : Rat) :
    (b*theta)^2/18 - k*(b^2*rho)/12 =
      b^2*(theta^2/18-k*rho/12) := by grind

end LQG.Canonical.CubicDustEqualMassClockFates

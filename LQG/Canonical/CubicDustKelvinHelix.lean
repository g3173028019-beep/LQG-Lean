import Std

namespace LQG.Canonical.CubicDustKelvinHelix

/-- Flat initial metric, Kxx=A, Kyy=Kzz=B, Kxy=Y, Kxz=Z and Kyz=0.
Units 8πG=1. All off-diagonal entries and their transposes enter K·K. -/
theorem normalDustEnergy (A B Y Z : Rat) :
    ((A+2*B)^2-(A^2+2*B^2+2*Y^2+2*Z^2))/2 =
      2*A*B+B^2-Y^2-Z^2 := by grind

/-- The compactly supported circular plane-wave envelope. Its transverse
momentum is (f_x cos−k f sin,sign (f_x sin+k f cos)).
The omega × grad f terms in the norm cancel exactly. -/
theorem helicalNorm (f fx k s c sig : Rat)
    (hc : s^2+c^2=1) (hh : sig^2=1) :
    (fx*c-k*f*s)^2+(sig*(fx*s+k*f*c))^2=fx^2+k^2*f^2 := by
  calc
    _ = (fx*c-k*f*s)^2+sig^2*(fx*s+k*f*c)^2 := by grind
    _ = (fx^2+k^2*f^2)*(s^2+c^2) := by rw [hh]; grind
    _ = _ := by rw [hc]; grind

/-- Full x derivative of the y,z contributions to J·curl J, through all
envelope derivatives. No infinite-volume or plane-wave boundary drop. -/
theorem axialCurlEnvelope (f fx fxx k s c sig : Rat) (hc : s^2+c^2=1) :
    sig*(fx*s+k*f*c)*((fxx-k^2*f)*c-2*k*fx*s)
    -(fx*c-k*f*s)*(sig*((fxx-k^2*f)*s+2*k*fx*c)) =
    sig*(k*f*fxx-k^3*f^2-2*k*fx^2) := by
  calc
    _=sig*(k*f*fxx-k^3*f^2-2*k*fx^2)*(s^2+c^2) := by grind
    _=_ := by rw [hc]; grind

/-- Any scalar calibration cancels its own derivative in a helicity
density. Coordinates p,q,r are a one-form, and Cx,Cy,Cz its curl. -/
theorem clockNormalization (p q r gx gy gz cx cy cz a : Rat) :
  (a*p)*(a*cx+gy*r-gz*q) + (a*q)*(a*cy+gz*p-gx*r)
    +(a*r)*(a*cz+gx*q-gy*p) = a^2*(p*cx+q*cy+r*cz) := by grind

/-- The centered curl diagnostic on exact helical samples. t=sin(kμ);
d=cos(kμ) is arbitrary in the identity. It is not asserted that this
diagnostic alone equals the complete graph primitive at kμ=O(1). -/
theorem centeredAxialTap (b s c sig t d : Rat) (hc : s^2+c^2=1) :
    (sig*b*c)*(-b*(s*d+c*t)+b*(s*d-c*t)) -
      (-b*s)*(sig*b*(c*d-s*t)-sig*b*(c*d+s*t)) =
      -2*sig*b^2*t := by
  calc
    _=(-2*sig*b^2*t)*(s^2+c^2) := by grind
    _=_ := by rw [hc]; grind

end LQG.Canonical.CubicDustKelvinHelix
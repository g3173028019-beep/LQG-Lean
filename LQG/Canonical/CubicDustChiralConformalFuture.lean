import Std

namespace LQG.Canonical.CubicDustChiralConformalFuture

/-- VII0 n1=0, n2=u, n3=v orthonormal structure constants.
Gamma_23^1=Gamma_32^1=(v-u)/2; evaluate the 11 component of curl
Schouten, whose trace correction has zero spatial derivative. -/
theorem magneticCotton (u v : Rat) :
    ((v-u)/2)*((v^2-u^2)/2-(u^2-v^2)/2) =
      (u-v)^2*(u+v)/2 := by grind

/-- Curl shear in the same oriented frame; the two transverse
principal expansion rates are Bdot ± Pdot. -/
theorem curlShear (u v b dp : Rat) :
    ((v-u)/2)*((b-dp)-(b+dp))=(u-v)*dp := by grind

/-- In the source Pdot asymptote (v²-u²)/(2Hlambda), multiplication
by u-v gives minus the boundary Cotton eigencomponent, not plus. -/
theorem frozenMagneticSign (u v : Rat) :
    (u-v)*(v^2-u^2)/2 = -((u-v)^2*(u+v)/2) := by grind

/-- For a signed helical wave at any material origin, the determinant
of the two transverse Fourier-quadrature vectors returns helicity*P².
A constant rotation of the two transverse axes has determinant one. -/
theorem markedHandedness (amp c s hand : Rat) (phase : c^2+s^2=1) :
    (amp*c)*(hand*amp*c)-(-amp*s)*(hand*amp*s) = hand*amp^2 := by
  calc
    _=hand*amp^2*(c^2+s^2) := by grind
    _=_ := by rw [phase]; grind

/-- Clean sufficient constants in the superhorizon-freeze bootstrap:
if k²/(a0 Hlambda)² times H0/Hlambda is at most 3/4, the
coefficient 2/9 in the error bound costs at most 1/6. -/
theorem freezeMargin : (2:Rat)/9*(3/4)=1/6 := by decide +kernel

end LQG.Canonical.CubicDustChiralConformalFuture

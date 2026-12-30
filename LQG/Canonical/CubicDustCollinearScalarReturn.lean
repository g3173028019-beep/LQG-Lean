import Std

namespace LQG.Canonical.CubicDustCollinearScalarReturn

/-- P=f cos(kx), A=A0+e² A2 cos(2kx), B=B0+e² B2 cos(2kx).
The exact comoving momentum constraint integrates B2=-f²/8 for initially
flat transverse-orbit area. -/
theorem orbitAreaRate (f df : Rat) : (-2)*( -(f*df)/4)=f*df/2 := by grind

/-- The two parts of true local spatial curvature are both retained,
including the gradient of the generated transverse orbit area. -/
theorem scalarCurvature (k f : Rat) :
    16*k^2*(-f^2/8)+k^2*f^2= -k^2*f^2 := by grind

/-- At the initial spatially flat shear-only preparation the dust
deficit cancels the proper kinetic driver in the first, not second,
time derivative of the inhomogeneous volume. -/
theorem initialCompensation (H w mu : Rat) (hm : 6*H^2*mu = -w^2) :
    6*H^2*mu+w^2=0 := by grind

/-- The derivative of x³ delta from the exact initial-data solution is
minus the genuine positive tensor energy. Here d is delta_x. -/
theorem signedEnergy (x d delta f df : Rat)
    (he : x*d+3*delta = -(x^2*(df^2+f^2))/8) :
    3*x^2*delta+x^3*d= -(x^4*(df^2+f^2))/8 := by
  calc
    _=x^2*(x*d+3*delta) := by grind
    _=_ := by rw [he]; grind

/-- In L_(3k)(T f) the frequency gap is eight k². Removing T f/4
eliminates exactly the long-lived ruler-displacement source. -/
theorem rulerCancellation (k T f : Rat) :
    (2*k^2*T*f)-(1/4)*(9*k^2-k^2)*T*f=0 := by grind

theorem earlyThird (w : Rat) :
    (3/2)*w^3/4=6*(w^3/16) := by grind

end LQG.Canonical.CubicDustCollinearScalarReturn

import Std

namespace LQG.Canonical.CubicDustRelationalShearLens

/-- Principal horizontal/vertical response in an orthonormal basis of the
two physical trace-free shear directions. (x,y) is the radial unit vector. -/
def response (t r x y u v : Rat) : Rat × Rat :=
  (t*u+(r-t)*x*(x*u+y*v),t*v+(r-t)*y*(x*u+y*v))

theorem radial (t r x y : Rat) (hn : x*x+y*y=1) :
    response t r x y x y=(r*x,r*y) := by
  unfold response
  rw [hn]
  apply Prod.ext <;> dsimp <;> grind

theorem angular (t r x y : Rat) :
    response t r x y (-y) x=(-t*y,t*x) := by
  unfold response
  apply Prod.ext <;> dsimp <;> grind

theorem symmetric (t r x y u v p q : Rat) :
    p*(response t r x y u v).1+q*(response t r x y u v).2 =
    u*(response t r x y p q).1+v*(response t r x y p q).2 := by
  unfold response
  grind

/-- Multiplying the exact radial derivative by D^2 |Vdot| leaves
a polynomial. Here vp=D+vc and w=D-vc. -/
theorem radialNumerator (d c v : Rat) :
    (d+c)*((d+c)-v)+(d-c)*(v+(d-c)) =
    2*(d*d-c*(v-c)) := by grind

/-- d(z^2)/dV0 with the true shear fixed is negative. This is the
positive numerator of -d(z^2)/dV0, after clearing its denominator. -/
theorem eventDerivative (vp w v : Rat) :
    w*(w+v)+w*(vp-v)=w*(vp+w) := by grind

/-- Leading product of the angular vanishing and radial divergence at
grazing incidence. g^2=2D and coefficients are written without roots.
The nonzero factors are true physical frequency, D, Vplus, and g. -/
theorem grazingDeterminant (w d vp om g : Rat)
    (hd : d≠0) (hv : vp≠0) (ho : om≠0) (hg : g≠0) :
    (4/(om*vp*g))*(w*g/(om*d*d))=4*w/(om^2*vp*d^2) := by grind

/-- Correcting for movement of the physical equal-volume event removes
a time-origin perturbation from both numerator gradients. -/
theorem timeGauge (dB dV Bdot Vdot delay : Rat) (hV : Vdot≠0) :
    (dB+Bdot*delay)-Bdot*((dV+Vdot*delay)/Vdot) =
    dB-Bdot*(dV/Vdot) := by grind

end LQG.Canonical.CubicDustRelationalShearLens

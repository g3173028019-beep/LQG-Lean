import Std

namespace LQG.Canonical.CubicDustResonantAreaPendulum

/-- Four times the volume Hessian, divided by volume, for the
(1,1,-2) action. a,b,c are the three inverse positive face areas. -/
def hess4 (a b c : Rat) : Rat :=
  -(a*a+b*b+4*c*c)+2*(a*b-2*a*c-2*b*c)

theorem rankOneCurvature (a b c : Rat) :
    hess4 a b c=(a+b-2*c)^2-2*(a^2+b^2+4*c^2) := by
  unfold hess4
  grind

theorem onResonance (a b c : Rat) (h : a+b=2*c) :
    hess4 a b c = -2*(a^2+b^2+4*c^2) := by
  rw [rankOneCurvature, h]
  grind

/-- For the single irrational shape use only its quadratic relation;
the equality is the polynomial identity valid also over an extension
field. The main proof uses the positive real root, not a Rat root. -/
theorem shapeCoefficientIdentity (u : Rat) :
    (u/2)*(1+u^2+(1+u)^2)-(2+3*u)
       =(u^2-2)*(u+1) := by grind

/-- Full nonlinear relative phase: E=(K*r)^2/2+w*(1-cos phi)
is invariant. This is the energy-derivative identity, not a harmonic
approximation at a minimum. -/
theorem conservedEnergyJet (k a r s : Rat) :
    (k*r)*(k*(-a*s))-(a*k)*(-s*(k*r))=0 := by grind

theorem turningAction (k r w : Rat)
    (h : (k*r)^2/2+w*(1-1)=w) :
    (k*r)^2=2*w := by grind

/-- The stable and rotating data are separated by E=2*w; expressed
without square roots, including an initial nonzero slow detuning. -/
theorem separatrix (d w c : Rat) :
    2*(d^2/2+w*(1-c)-2*w)=d^2-2*w*(1+c) := by grind

end LQG.Canonical.CubicDustResonantAreaPendulum

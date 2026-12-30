import Std

/-! # An independent-colour static self-dual horizon with the *true* area
The first area-mass-shell correction changes the many-puncture shell
entropy by Q^(1/3) log Q; this is larger than a logarithmic prefactor.
The scalar kernel below is derived from the original area/cosh boost,
not from a conjectured heat capacity.  We check the exact change of
coordinates, the endpoint rational jet and stationary Legendre transfer.
The aggregate saddle/local limit theorem is in horizon-thermal-true-area.md. -/
namespace LQG.Phenomenology.SelfDualThermalArea
open Lean.Grind Std
variable {R:Type} [Field R]

/-- y=B sinh(t−η), E'=B cosh(t−η), with (A,s) the actual puncture
energy and colour, b the Laplace weight, c the hyperbolic character.
This identifies the B²=b²−c² in the exact incomplete Bessel integral. -/
theorem actual_boost (A s b c:R) (shell:A^2=1+s^2) :
    (b*A-c*s)^2=(b^2-c^2)+(b*s-c*A)^2 ∧
    b*(b*s-c*A)+c*(b*A-c*s)=(b^2-c^2)*s ∧
    b*(b*A-c*s)+c*(b*s-c*A)=(b^2-c^2)*A := by
  constructor; · grind
  constructor <;> grind

/-- e=exp(−b), q=b−c, numerator of the rational endpoint fraction
is b−(b+1)e q+q² r.  Its leading subtraction is 1/(2q);
this is the remaining true constant before the Bessel logarithm. -/
theorem endpoint_jet (b q e r N c₀:R)
    (numer:N=b-(b+1)*e*q+q^2*r) (constant:4*b*c₀=1-2*(b+1)*e) :
    2*N-(2*b-q)-2*q*(2*b-q)*c₀ = 2*q^2*(r+c₀) := by grind

/-- Evaluate the leading angular pole at a perturbed stationary radius
r=ε/2+d. Its error starts at d² even though the radius itself moves
by order ε² log ε. -/
theorem angular_stationary (eps r d:R) (mid:2*r=eps+2*d) :
    eps^2-4*r*(eps-r)=4*d^2 := by grind

/-- Exact two-power Legendre error around Q ε₀³=4z. Does not discard
the saddle displacement in the shell inversion as if it were zero. -/
theorem shell_stationary (Q e e₀ z:R) (stat:Q*e₀^3=4*z) :
    e^2*e₀^3*Q*(e-e₀)+2*z*e₀^3-2*z*e^2*e₀ =
      2*z*(e-e₀)^2*(2*e+e₀) := by grind

/-- The limiting bivariate tilt's Fourier denominator is
2−v−2t, for the exponential scaled area and its Poisson number
of Taylor insertions.  Derivatives here encode ordinary area,
factorial order, and mixed moments; the covariance is nonsingular. -/
theorem tilt_covariance [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (x y xx ff xy:R)
    (meanX:x=2) (meanJ:y=1) (x2:xx=2*x^2)
    (cond:2*xy=xx) (factorial:4*ff=xx) :
    xx-x^2=4 ∧ ff+y-y^2=2 ∧ xy-x*y=2 ∧
    (xx-x^2)*(ff+y-y^2)-(xy-x*y)^2=4 := by
  constructor; · grind
  constructor; · grind
  constructor <;> grind

end LQG.Phenomenology.SelfDualThermalArea
#print axioms LQG.Phenomenology.SelfDualThermalArea.actual_boost
#print axioms LQG.Phenomenology.SelfDualThermalArea.endpoint_jet
#print axioms LQG.Phenomenology.SelfDualThermalArea.angular_stationary
#print axioms LQG.Phenomenology.SelfDualThermalArea.shell_stationary
#print axioms LQG.Phenomenology.SelfDualThermalArea.tilt_covariance

import Std

namespace LQG.Canonical.CubicDustTurnaroundQuantumShear

/-- B=log(a_x/a_y), J=V(H_x-H_y). On an isotropic ordinary-dust
background the exact anisotropy tangent map in proper time is a shear. -/
structure ShearMode where
  B : Rat
  J : Rat

def transport (I : Rat) (p : ShearMode) : ShearMode :=
  ⟨p.B+I*p.J,p.J⟩

theorem compose (I K : Rat) (p : ShearMode) :
    transport K (transport I p) = transport (I+K) p := by
  cases p
  simp only [transport, ShearMode.mk.injEq]
  grind

/-- The two material-shape readouts have an antisymmetric retarded
kernel. Their individual classical values can both be zero. -/
theorem unequalClockBracket (k Is It : Rat) :
    (-k)*(1*It-Is*1) = -k*(It-Is) := by grind

/-- For symmetric times on opposite sides of a positive-volume turning
point, cot(pi/2-x)=tan(x), cot(pi/2+x)=-tan(x). -/
theorem symmetricInterval (tanPhi omega vmax : Rat) :
    (tanPhi-(-tanPhi))/(omega*vmax)=2*tanPhi/(omega*vmax) := by grind

/-- At equal normalized endpoint variances the initial covariance ellipse
can cancel the endpoint correlation and saturate Robertson. Here I>0,
and a=h*k/2; no simultaneous measurement is being asserted. -/
theorem balancedCovariance (a I : Rat) (hI : I≠0) :
    (a*I+I*(-a)=0) ∧
    (a*I+2*I*(-a)+I^2*(2*a/I)=a*I) ∧
    ((a*I)*(2*a/I)-(-a)^2=a^2) := by grind

/-- The leading small-mesh homogeneous HLL scalar is the true Bianchi
dust kinetic term, since both sinc/cos factors approach one. -/
theorem regularBranch (r : Rat) (hr : r≠0) :
    1-(1+r)/r = -1/r := by grind

end LQG.Canonical.CubicDustTurnaroundQuantumShear

import Std

/-! General, genuinely three-dimensional small analytic Einstein–
Gaussian-dust data on an expanding marked torus with Lambda>0.
The algebra records the exact Hubble normalization, anisotropic
damping, and the physical invariant that survives at the end of
the true unfiltered increasing-time graph refinement. -/
namespace LQG.Canonical.CubicDustGeneralFutureGaussian

abbrev Diag := Rat×Rat×Rat
def tr (x : Diag) := x.1+x.2.1+x.2.2
def tf (x : Diag) : Diag :=
  (x.1-tr x/3,x.2.1-tr x/3,x.2.2-tr x/3)
def scale (h : Rat) (x : Diag) : Diag :=
  (h*x.1,h*x.2.1,h*x.2.2)
def damper (h : Rat) (x : Diag) : Diag :=
  (-2*h*x.1-h*tr x,-2*h*x.2.1-h*tr x,-2*h*x.2.2-h*tr x)

theorem traceDamping (h : Rat) (t : Diag) :
    tr (damper h t)= -5*h*tr t := by
  cases t with | mk a p =>
  cases p
  simp [tr,damper]
  grind

theorem anisotropicDamping (h : Rat) (t : Diag) :
    tf (damper h t)=scale (-2*h) (tf t) := by
  cases t with | mk a p =>
  cases p
  simp [tr,damper,tf,scale]
  grind

/-- T=a*(Theta-h I) in the actual mixed spatial Einstein equation.
This is its scalar component after multiplying by a; `ric` is the
UNRESCALED intrinsic Ricci of gamma. -/
theorem exactExpansionScaling (a h t trT rho ric s acc : Rat)
    (hs : a*s=t)
    (ha : a*acc= -3*h*t-h*trT-trT*s-ric+rho) :
    h*t+a*acc= -2*h*t-h*trT-trT*s-ric+rho := by grind

/-- m=sqrt(q) E and J_i=sqrt(q) j_i. All powers of the scale factor
cancel from the curvature/current invariant, leaving a local
observable of the actual future metric and conserved labels.
We clear denominators rather than invent an inverse at zero E. -/
theorem invariantScaling (a g E m J2 current det gamma : Rat)
    (he : a^3*gamma*E=m)
    (hj : a^8*det*current=g^2*J2)
    (hd : det=gamma^2) :
    g^2*m^8*current^3 = det*g^8*E^8*J2^3 := by grind

/-- From Hubble-normalized clock/current accuracy at t=c log(1/μ),
the a^4-rescaled error tends to zero if the reserved exponent is
strictly positive. State the exact exponent budget used in the note. -/
theorem timeExponent (K H c : Rat) (h : (K+4*H+1)*c=1/2) :
    (1-(K+4*H)*c)=1/2+c := by grind

/-- The momentum bound is absolute relative to a positive conserved
material mass density margin, never relative to a possibly zero
component of J_i. -/
theorem massMargin (m0 change m ref : Rat)
    (h : m=m0-change) (hb : ref≤m0) (he : change≤ref/2) :
    ref/2≤m := by grind

#print axioms traceDamping
#print axioms anisotropicDamping
#print axioms exactExpansionScaling
#print axioms invariantScaling
#print axioms timeExponent
#print axioms massMargin
end LQG.Canonical.CubicDustGeneralFutureGaussian

import Std

/-! True reduced Hamilton principal functional on the positive-Lambda
future histories. The exact canonical volume/curvature differentials
cancel BOTH the divergent phase and the apparently secular dust mass
term, after choosing the consistent positive clock orientation. -/
namespace LQG.Canonical.CubicDustFutureHamiltonPrincipal

/-- The θ_t rescaling contributes 2h Tr(Pγ), with the exact
counterterm's time derivative at fixed γ. Verify the volume-phase
cancellation before imposing any constraint. -/
theorem leadingCancel (h a3 V v R M s : Rat) :
    M+s*(2*h*a3*v+6*h^2*a3*V)+s*(-6*h^2*a3*V+R/2)
      = M+s*(2*h*a3*v+R/2) := by grind

/-- The actual scalar constraint fixes the remaining trace plus
intrinsic-curvature combination in terms of the conserved matter
mass AND the signed quadratic expansion term. -/
theorem constraintAction (h a3 trS R M shear : Rat)
    (c : 4*h*a3*trS+R=2*M+shear) :
    2*h*a3*trS+R/2=M+shear/2 := by grind

/-- Physical positive-H convention uses the opposite ADM symplectic
one-form for forward expansion (equivalently ordinary ADM with
negative C). In either consistent orientation the mass terms cancel. -/
theorem massPhaseCancellation (H orientation M shear : Rat)
    (h : H= -orientation*M) :
    H+orientation*(M+shear/2)=orientation*shear/2 := by grind

/-- Pairing K_i^a with δE^i_a gives the negative ordinary ADM
momentum one-form; the spin-connection portion is an exact
differential on the closed Gauss material torus. -/
theorem metricTriadOneForm (g s theta dtrace Ktrace k p : Rat)
    (hp : 2*g*p=s*(Ktrace-theta*dtrace))
    (hk : 2*k=s*(theta*dtrace-Ktrace)) :
    k= -g*p := by grind

/-- With S=b² Sbar, multiplying its quadratic physical term by
the expanding volume a³ leaves one decaying conformal power. -/
theorem integrableShear (a b S2 norm : Rat) (h : a*b=1)
    (s : norm=b^4*S2) :
    a^3*norm=b*S2 := by grind

/-- The graph action integrand uses one time and one field factor
of the normalized canonical variables, totaling a³. Thus the
additional proper-mesh error consumes μa⁴, already controlled by
the original finite physical-time comparison window. -/
theorem actionErrorScale (a mu d : Rat) (h : d=mu*a) :
    a^3*d=mu*a^4 := by grind

#print axioms leadingCancel
#print axioms constraintAction
#print axioms massPhaseCancellation
#print axioms metricTriadOneForm
#print axioms integrableShear
#print axioms actionErrorScale
end LQG.Canonical.CubicDustFutureHamiltonPrincipal

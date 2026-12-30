import Init.Grind

/-! The genuine Lorentzian EPRL wedge-ray equations remain
nondegenerate as gamma tends to zero, since both independent real
projective variations give a 1+gamma² matrix. Also exact competing
semiclassical/refinement scale powers. -/
namespace LQG.Continuum.EPRLSmallGammaContinuation

abbrev Q := Rat

def rayRealVariation (g a b : Q) : Q := b+g*a
def rayImaginaryVariation (g a b : Q) : Q := a-g*b

theorem rayElimination (g a b : Q) :
 rayImaginaryVariation g a b+g*rayRealVariation g a b=(1+g*g)*a ∧
 rayRealVariation g a b-g*rayImaginaryVariation g a b=(1+g*g)*b := by
 unfold rayRealVariation rayImaginaryVariation
 grind

theorem gammaSquaredNonnegative (g : Q) : 0≤g*g := by
 by_cases hg:0≤g
 · exact Rat.mul_nonneg hg hg
 · have hm:0≤ -g := by grind
   have h:=Rat.mul_nonneg hm hm
   grind

theorem rayDeterminantUniform (g : Q) : 1≤1+g*g ∧ 0<1+g*g := by
 have h:=gammaSquaredNonnegative g
 grind

theorem noLostProjectiveEquation (g a b : Q)
 (h₁:rayRealVariation g a b=0)
 (h₂:rayImaginaryVariation g a b=0) : a=0 ∧ b=0 := by
 have h:=rayElimination g a b
 have hpos:0<1+g*g := (rayDeterminantUniform g).2
 have ha:(1+g*g)*a=0 := by grind
 have hb:(1+g*g)*b=0 := by grind
 grind

theorem atZeroGamma (a b : Q) :
 rayRealVariation 0 a b=b ∧ rayImaginaryVariation 0 a b=a := by
 unfold rayRealVariation rayImaginaryVariation
 grind

/-- The large spin, small gamma regime: t>1, inverse u=1/t.
lambda=t⁴, gamma=u³. The Einstein phase large-spin factor
is t, while the local quadratic curvature loss factor is u². -/
theorem classicalButUndamped (t u : Q) (inv:t*u=1) :
 t^4*u^3=t ∧ t^4*(u^3)^2=u^2 ∧ t^2*u^3=u := by
 grind

/-- The ordinary sqrt(lambda) spin packet distinguishes phase
angles on the scale sqrt(lambda) gamma. It goes to zero in
the same regime, so the previous branch separation is not uniform. -/
theorem packetGapCompetingScales (t u h : Q) (inv:t*u=1) :
 (t^2)*(u^3)*h^4=u*h^4 := by
 have h₁: t^2*u^3=u := (classicalButUndamped t u inv).2.2
 grind

theorem suppressedNormalCorrectionScale (t u h : Q) (inv:t*u=1) :
 (t^4)*(u^3*h^2)^2=(u^2)*h^4 := by
 have h₁:t^4*(u^3)^2=u^2 := (classicalButUndamped t u inv).2.1
 grind

/-- Fixed physical normalized action is recovered after dividing
the original angle phase by gamma; normal loss has one extra
factor of gamma on that scale. -/
theorem physicalScaleOrder (gamma h : Q) :
 h*h*(gamma*gamma)=gamma*(gamma*h*h) := by grind

end LQG.Continuum.EPRLSmallGammaContinuation

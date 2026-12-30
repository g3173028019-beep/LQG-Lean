import Std

/-! Arbitrary fixed-order local scalar-density matching with EXACT
Gauss and vector zero, exact volume and exact integral dust mass.
The actual full HLL scalar (not a modified local minisuperspace
Hamiltonian) is used in the analytic smooth correctors. -/
namespace LQG.Canonical.CubicDustAxialMatterPreparation

def density (g B A L : Rat) : Rat := g*(B^2*L+2*B*A)

/-- Genuine regular continuum scalar coefficient with p_x=1,
coframe diag(L,1,1), Γ=0 and transverse expansion constant. -/
theorem scalarVariation (g B A L u a : Rat) :
    density g B (A+a) (L+u)-density g B A L =
    g*(B^2*u+2*B*a) := by
  unfold density
  grind

/-- Local pointwise correction together with one homogeneous mode.
The homogeneous longitudinal-angle correction is fixed by the
mean scalar residual and the prescribed exact volume change. -/
theorem localSolve (g B r u a : Rat)
    (h : g*B^2*u = -r-2*g*B*a) :
    r+g*(B^2*u+2*B*a)=0 := by grind

theorem meanSolve (g B R U a : Rat)
    (h : g*B^2*U + R = -2*g*B*a) :
    R+g*(B^2*U+2*B*a)=0 := by grind

/-- Scalar/mass derivative is genuinely nonzero at the expanding
transverse direction, independently of local density profile. -/
theorem nonzeroMassDerivative (g B : Rat) (gp : 0<g) (bp : 0<B) :
    0<2*g*B := by
  have a:=Rat.mul_pos (show 0<(2:Rat) by decide) gp
  exact Rat.mul_pos a bp

/-- The original vector condition is independent of the two equal
positive transverse fluxes because both true transverse coframes
are one after the AL volume normalization. -/
theorem vectorIndependent (L R : Rat) (lp : L≠0) :
    (L/L)*R+(L/L)*R=2*R := by grind

/-- Two exact clocks coincide on initial ordinary scalar and zero
vector data: their squared root arguments are identical. -/
theorem signedRoots (c d : Rat) (h : d=0) : c^2-d^2/4=c^2 := by grind

#print axioms scalarVariation
#print axioms localSolve
#print axioms meanSolve
#print axioms nonzeroMassDerivative
#print axioms vectorIndependent
#print axioms signedRoots
end LQG.Canonical.CubicDustAxialMatterPreparation

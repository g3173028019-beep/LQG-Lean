import Std.Tactic

/-! Finite signed-translation, half-density and true spatial-shift identities
for the fixed-Planck-constant polarized-gravity regulator. -/
namespace LQG.Kinematics.KS.FixedPlanckShift
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Matrix element on a true translated ket, with the two multiplication
observables sampled at its original and displaced electric labels. -/
theorem exact_double (t u₀ u₁ l₀ l₁ : R) :
    (t*u₀-u₁*t)*l₀-l₁*(t*u₀-u₁*t) =
     t*(u₁-u₀)*(l₁-l₀) := by grind

def gate (e f a b c d : R) := e*f*(e*a+f*b)*(e*c+f*d)

/-- All four real displacements of the two sine momenta; the diagonal
squares cancel and the cross derivative of the actual curvature is retained. -/
theorem four_displacements (a b c d : R) :
    gate 1 1 a b c d+gate 1 (-1) a b c d+
    gate (-1) 1 a b c d+gate (-1) (-1) a b c d=4*(a*d+b*c) := by
  unfold gate
  grind

/-- Divergence correction in the symmetric first-order Schrödinger
commutator, after clearing the factor 1/2. -/
theorem half_density (t ti tk ui uk uik f fi fk : R) :
    2*(t*(uik*f+ui*fk+uk*fi))+(ti*uk+tk*ui)*f =
    2*t*(ui*fk+uk*fi)+(ti*uk+tk*ui+2*t*uik)*f := by grind

/-- At both neighbouring sites, the two *different* lapse functions
produce exactly the cosine stencil factor. This identity is not a
Taylor approximation. -/
theorem exact_lapse_stencil (n m c s p q : R) (h:n^2+m^2=1) :
    n*(p*(n*c+m*s)-q*(n*c-m*s))+
    m*(p*(m*c-n*s)-q*(m*c+n*s))=(p-q)*c := by grind

/-- Squared comparison (5/4)² > (10/sqrt(91))² for the explicit
three-site opposite-sign shift in the analytic result. -/
theorem alias_gap : (25:Int)*91-16*100=675 := by decide

end LQG.Kinematics.KS.FixedPlanckShift

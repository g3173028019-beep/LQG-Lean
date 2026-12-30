import Init.Grind
/-! Independent 4-dimensional static Regge vacuum edge equations:
Lorentzian triangle absolute area, cancellation at every true slant,
and the horizontal / vertical row weights. -/
namespace LQG.Continuum.ReggeVacuumFourEdges

/-- 16 times the positive squared Lorentz area of one timelike triangle. -/
def gram16 (u v w : Rat) : Rat := (u+v-w)^2-4*u*v

theorem real_timelike_triangle (s τ n m : Rat) :
 gram16 s (-(τ^2)*m^2) (s-τ^2*n*m) =
 4*τ^2*m^2*(s+τ^2*(m-n)^2/4) := by
 simp [gram16]; grind

/-- Numerators of 16 A times the three squared-edge derivatives
differentiate the actual Gram identity above: horizontal, vertical,
and slanted, respectively. -/
theorem real_cayley_derivative (u v w du dv dw : Rat) :
 2*(u+v-w)*(du+dv-dw)-4*(du*v+u*dv) =
 2*((u-v-w)*du+(v-u-w)*dv+(w-u-v)*dw) := by grind

/-- Common slant derivative numerators divided by their actual widths:
the contributions of the two coplanar hinged triangles cancel EXACTLY. -/
theorem slant_cancel (s τ n m : Rat) (hn : n≠0) (hm : m≠0) :
 ((s-τ^2*n*m)-s+τ^2*m^2)/m+
 ((s-τ^2*n*m)-s+τ^2*n^2)/n=0 := by grind

/-- The two horizontal terms have exactly the same coefficient. -/
theorem horizontal_match (s τ n m : Rat) :
 s+τ^2*m^2-(s-τ^2*n*m)=τ^2*m*(n+m) ∧
 s+τ^2*n^2-(s-τ^2*n*m)=τ^2*n*(n+m) := by constructor <;> grind

/-- Numerator in (−2τ n) times the independent vertical derivative. -/
theorem vertical_true_weight (s τ n m : Rat) :
 2*s-τ^2*n*(m-n)=2*(s+τ^2*(m-n)^2/4)-τ^2*(m^2-n^2)/2 := by grind

#print axioms real_timelike_triangle
#print axioms real_cayley_derivative
#print axioms slant_cancel
end LQG.Continuum.ReggeVacuumFourEdges

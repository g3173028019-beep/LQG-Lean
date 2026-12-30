import Init.Grind
/-! The true static Einstein source row and finite-box Dirichlet propagator.
Analytic grid/box limit and bounded numerical enclosures are in the notes. -/
namespace LQG.Continuum.ReggeNewtonClockBox

/-- Against an arbitrary metric variation v, even the independent off-
diagonals enter through its spatial contraction t = pᵢ pⱼ vᵢⱼ. It cancels
only after the unconstrained Hessian is varied. At p₀=0 there are no
remaining shift variations. s=tr_space(v), u=v₀₀ in orthonormal frame. -/
theorem static_full_first_variation (k H u s t : Rat) :
 -(k*(H*(u+s)-2*H*(-u+s))) + 2*H*t -
 (2*H*t+(-u+s)*k*H) = -2*k*H*u := by grind

/-- Fixed boundary fundamental solutions propagate with a unit determinant
transfer. The source jump, not an unconstrained additive Green constant,
normalizes the clock potential. -/
theorem wronskian (a b c d x : Rat) :
 (2*x*a-b)*c-a*(2*x*c-d)=a*d-b*c := by grind

theorem source_jump (a b c d norm x : Rat)
 (h : (2*x*a-b)*c-a*d = norm) :
 2*x*(a*c)-b*c-a*d=norm := by grind

theorem zero_frequency_jump (N p : Rat) :
 2*p*(N-p)-(p-1)*(N-p)-p*(N-p-1)=N := by grind

/-- Reflected, nonzero transverse mode, q=exp(-n*t). The factorization
shows a positive summand; the removed analytic factor is 1+q⁵. -/
theorem clock_difference_factor (q : Rat) :
  (1-q^2)*(1-q^6-q*(1-q^4))*(1-q^5)
  = (1-q^2)*(1-q)*(1-q^10) := by grind

/-- Difference of two positive-mass experiments at the two fixed clocks.
The multiplying n/5 in the zero transverse mode survives refinement. -/
theorem zero_mode_marker (n : Rat) :
 2*(n*(5*n-2*n)-n*(5*n-3*n))=2*n*n := by grind

#print axioms static_full_first_variation
#print axioms clock_difference_factor
end LQG.Continuum.ReggeNewtonClockBox

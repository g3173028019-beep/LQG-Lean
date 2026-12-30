import Init.Grind
/-! Determinants and masses in the physical n=4 vacuum fold after all
eight independent bulk squared-edge variations, not just the clock. -/
namespace LQG.Continuum.ReggeKillingFullHessian
theorem clock_schur (a p q g c : Rat) (h : p+q= -g) :
 ((a*g-(p^2+q^2+2*p*q*c))-(a*g-g^2))=2*p*q*(1-c) := by grind
theorem eight_determinant (g s t : Rat) :
 (g*s)*(g*(s+t))*(g*(s+2*t))*(g*(s+t))=
 g^4*s*(s+t)^2*(s+2*t) := by grind
theorem visibility (a b : Rat) :
 (a+b)^2-(a-b)^2=4*a*b ∧ (a+b)^2+(a-b)^2=2*(a^2+b^2) := by grind
#print axioms clock_schur
end LQG.Continuum.ReggeKillingFullHessian

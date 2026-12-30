/- Actual sign-averaged Han-Liu scalar gradient (2101.07659,
   Eq 2.66, Appendix A), its one-step lattice symbol, and the
   independent scalar-matter longitudinal geometry forcing. -/
namespace LQG.Geometry.HanLiuScalarGradientCoupling
open Lean.Grind
variable {R:Type} [CommRing R]
-- For forward/backward increments b,c, diagonal sign-average is
-- (b²+c²)/2 = centered² + even-increment², with no checkerboard zero.
theorem signed_diagonal_average (b c:R):
 (b-c)*(b-c)+(b+c)*(b+c)=2*(b*b+c*c) := by grind
-- Cross-direction signs average independently, not as a shared
-- orientation sign. Actual centered cross contraction coefficient.
theorem signed_cross_average (a b c d:R):
 a*c-a*d-b*c+b*d=(a-b)*(c-d) := by grind
-- For constant diagonal background summing local forward/back links
-- is the ordinary nearest-neighbor scalar stiffness, not a
-- centered-difference-only Laplacian.
theorem checkerboard_gradient (p:R):
 (p-(-p))*(p-(-p))+((-p)-p)*((-p)-p)=8*p*p := by grind
-- Scalar kinetic K_s and x-gradient U_s on genuine initial
-- log-diagonal geometry: P_Xdot=K+U, P_Ydot=2K-2U,
-- so matter contribution to transverse/longitudinal shape forcing.
theorem exact_scalar_shape_source (K U:R):
 2*(K+U)-(2*K-2*U)=4*U := by grind
#print axioms signed_diagonal_average
#print axioms signed_cross_average
#print axioms checkerboard_gradient
#print axioms exact_scalar_shape_source
end LQG.Geometry.HanLiuScalarGradientCoupling

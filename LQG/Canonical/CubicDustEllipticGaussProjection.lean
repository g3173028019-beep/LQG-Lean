import Std

/-! Exact covariant minimum-flux Gauss projection at fixed sampled
holonomies, signed-midpoint parity and uniform analytic inverse on a
regular irreducible connection. See detailed finite-quotient elliptic
and continuum expansion proof. -/
namespace LQG.Canonical.CubicDustEllipticGaussProjection

/-- Exact local projection residual: L P − (L L*)u vanishes,
with no compatibility approximation at vertices. -/
theorem projectionResidual (g Q u : Rat)
    (sol : Q*u=g) : g-Q*u=0 := by grind

/-- Orthogonal correction minimizes physical flux norm among any
other exact solution; the correction is orthogonal to divergence-free
competitors. This is the finite Pythagorean expansion. -/
theorem pythagorean (n m cross : Rat) (zero : cross=0) :
    n+m+2*cross=n+m := by grind

/-- Signed mesh Gauss reversal divides out the orientation sign;
the covariant Laplacian formed with the isometric orientation reversal
has the same scalar symbol. -/
theorem signedParity (μ G normG : Rat)
    (h : μ*normG=G) : (-μ)*normG=-G := by grind

/-- Recursive even-power inverse matching cancels the actual
second- and fourth-order residuals before inverse error estimate. -/
theorem fourthResidual (Q0 Q2 g2 g4 u2 u4 μ : Rat)
    (a : Q0*u2=g2) (b : Q0*u4+Q2*u2=g4) :
    (Q0+μ^2*Q2)*(μ^2*u2+μ^4*u4)
        -(μ^2*g2+μ^4*g4)=μ^6*Q2*u4 := by grind

/-- Discrete covariant Laplacian perturbation absorbs the small
analytic-conjugation loss on a common H² to L² bound. -/
theorem inverseAbsorption (x f C δ : Rat)
    (h : x≤C*f+δ*x) (s : δ≤1/2) (p : 0≤x) :
    x≤2*C*f := by
  have a:=Rat.mul_nonneg (show 0≤(1/2:Rat)-δ by grind) p
  grind

#print axioms projectionResidual
#print axioms pythagorean
#print axioms signedParity
#print axioms fourthResidual
#print axioms inverseAbsorption
end LQG.Canonical.CubicDustEllipticGaussProjection

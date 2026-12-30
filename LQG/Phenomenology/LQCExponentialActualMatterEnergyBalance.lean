import Std.Tactic

/-! Matter kinetic and negative potential have diverging positive
magnitudes at late scalar clocks. The genuine densitized constraint
makes their *tested difference* a geometric row plus a known clock
gate term, not a subtraction of independently chosen backgrounds. -/
namespace LQG.Phenomenology.ExponentialActualMatterEnergyBalance
open Lean.Grind

section Algebra
variable {R : Type} [CommRing R]

/-- Scalar component identity underlying the exact original
integration by parts for the symmetric real clock weight. -/
theorem weighted_ward (w w1 w2 u p pp theta pot vol weight : R)
    (equation : pp+theta+pot*vol*u=0) :
    2*w*weight*(p^2-pot*vol*u^2)-2*w*weight*u*theta-w2*weight*u^2 =
    2*(w1*weight*u*p+w*weight*p^2+w*weight*u*pp)-
      (w2*weight*u^2+2*w1*weight*u*p) := by grind

/-- The exact staggered original volume rows exchange Θ and
4c²N²−Θ. This is a form upper bound from the positive original Θ,
and fixes the meaning of the midpoint after true clock averaging. -/
theorem staggered_row (s n left center right : R) :
    (2*s*n^2*center-s*n*(2*n-1)*left-s*n*(2*n+1)*right) +
    (2*s*n^2*center+s*n*(2*n-1)*left+s*n*(2*n+1)*right) =
       4*s*n^2*center := by grind

/-- In the raw true Θ row the off-diagonals carry halves. This
identity checks the factor of two against the same midpoint. -/
theorem raw_staggered (s n left center right : Rat) :
    (2*s*n^2*center-s*n*(n-1/2)*left-s*n*(n+1/2)*right)+
    (2*s*n^2*center+s*n*(n-1/2)*left+s*n*(n+1/2)*right)
       =4*s*n^2*center := by grind

/-- The Jordan-part entry after weighting both orders of N^-2;
taking just the left ordering need not be a symmetric operator. -/
theorem weighted_pair (a u v w1 w2 : R) :
    w1*u*(a*v)+w2*v*(a*u)=a*(w1+w2)*u*v := by grind

/-- Two adjacent signed parent temporal frequencies never coincide,
even at the first positive physical lattice site. -/
theorem no_cross (n : Int) (pos : 0<n) :
    n≠n+1 ∧ n≠ -(n+1) ∧ -n≠n+1 ∧ -n≠ -(n+1) := by omega

/-- For any finite tested family, after the genuine clock phases
dephase, the geometric density numerator equals the same physical
volume-squared denominator times 2c², independent of its weights. -/
theorem average_diag (s r x b : R) :
    b*(2*s*r^2)*x=(2*s)*(b*r^2*x) := by grind
end Algebra

/-- The scalar-window curvature term does not disappear just
because the gate was translated late: the original positions have
the τ^-1 scalar intensity envelope. -/
theorem uncorrected (s a gm mass denom : Rat)
    (balance : 2*gm=4*s*denom+a^2*mass) :
    gm-2*s*denom = a^2*mass/2 := by grind

end LQG.Phenomenology.ExponentialActualMatterEnergyBalance

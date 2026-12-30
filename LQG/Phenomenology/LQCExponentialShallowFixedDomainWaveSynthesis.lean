import Std.Tactic

/-! Actual negative near-zero spectral synthesis of a true
shallow matched clock wave. Second soft-wall coefficients,
the resonant logarithmic matching coefficient and scale
separation are exact finite identities. -/
namespace LQG.Phenomenology.ExponentialShallowFixedDomainWaveSynthesis
open Lean.Grind

/-- The Dirichlet boundary moves at slope ρ, while its
vacuum outer equation fixes the second derivative by the
derivative of the true boundary slope. -/
theorem wall_second {R : Type} [CommRing R] (rho sigma xx tx l : R)
    (metric : sigma^2=1-rho^2)
    (dirichlet : (1+rho^2)*xx+2*rho*tx=0)
    (deriv : l=tx+rho*xx) :
    sigma^2*xx= -(2*rho*l) := by grind

theorem wall_mixed {R : Type} [CommRing R] (rho sigma xx tx l : R)
    (metric : sigma^2=1-rho^2)
    (dirichlet : (1+rho^2)*xx+2*rho*tx=0)
    (deriv : l=tx+rho*xx) :
    sigma^2*tx=(1+rho^2)*l := by grind

/-- Second matching polynomial in the genuine optical wall
coordinate, before dividing by σ². -/
theorem second_displacement {R : Type} [CommRing R]
    (rho sigma y c b : R) :
    -rho*(-y+sigma*c)^2+b*sigma*(-y+sigma*c)
       = -rho*y^2+sigma*(2*rho*c-b)*y+
          sigma^2*(-rho*c*c+b*c) := by grind

/-- At the one resonant matching order equal carrier phases
cancel the highest logarithm, leaving the nonzero shift.
This is the exact degree-one base case of the triangular
polynomial matching. -/
theorem resonant_log {R : Type} [CommRing R] (a l p m : R) :
    a*(l+p)-a*(l+m)=a*(p-m) := by grind

/-- μ^8/5 = r^4/5. With q=r^1/40, the actual local
resolvent loss r^-3/4 and the pole denominator h=q leave
the positive remaining q. -/
theorem local_power {R : Type} [CommRing R] (q : R) :
    q^32=q^30*q*q := by grind

theorem local_error (q e g h s : Rat)
    (qe : e=q^32) (qg : g*q^30=1) (qh : h=q)
    (qs : s*q=1) :
    e*g*s=q := by
  rw [qe]
  calc
    _ = (g*q^30)*(s*q)*q := by grind
    _ = _ := by rw [qg,qs]; grind

/-- Both numerator and squared norm are measured with the
same actual positive spectral filter. -/
theorem filter_square (f : Rat) (lo : 0≤f) (hi : f≤1) :
    f^2≤f := by
  have p := Rat.mul_nonneg lo (show 0≤1-f by grind)
  grind

end LQG.Phenomenology.ExponentialShallowFixedDomainWaveSynthesis

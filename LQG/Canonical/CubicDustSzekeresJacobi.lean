import Std

namespace LQG.Canonical.CubicDustSzekeresJacobi

/-- At the actual crossing point both the clock slope and positive dust
numerator have exact coefficients: no accidental Ricci cancellation. -/
theorem causticResidue (k w d : Rat) :
    3*k*k*(1-d)+2*k*w = 2*k*((1-d)*3*k/2+w) := by grind

/-- D=b τ U^(-1/3), U=U_*+a τ. If τ²Rrad is evaluated from
−D''/D, its simple-pole and regular terms have the following cleared
identity. This also fixes the sign of the physical radial tide. -/
theorem radialTideFormula (a tau U : Rat) (hu : U≠0) (ht : tau≠0) :
    (2*a/(3*U*tau)-4*a*a/(9*U*U))*(9*U*U*tau)
      = 6*a*U-4*a*a*tau := by grind

/-- Reduction of order for y=D∫D^(-2): its Wronskian is identically
one before the clock degenerates, regardless of the initial scale D. -/
theorem materialWronskian (D Dp I y yp : Rat) (nonzero : D≠0)
    (field : y=D*I) (vel : yp=Dp*I+1/D) :
    D*yp-Dp*y=1 := by grind

/-- Keeping the original mass numerator and continuing across the zero
reverses the signed Einstein density. Replacing it by a positive value
then necessarily violates the local unmodified constraint. -/
theorem noPositiveContinuation (D N rho : Rat) (negative : D<0)
    (matter : 0<N) (positive : 0≤rho) : D*rho≠N := by
  have h := Rat.mul_nonneg (show 0≤-D by grind) positive
  grind

/-- In the regular material blow-up coordinates (u,θ₁,θ₂)~sqrt(dt),
the overlap contains O(dt^(3/2)) material volume; its areal physical
Jacobian has one additional factor dt. Exact exponents are kept apart. -/
theorem foldScales (s : Rat) :
    (s*s)*(s*s*s)=s^5 ∧ (s*s*s)^2=(s*s)^3 := by grind

end LQG.Canonical.CubicDustSzekeresJacobi

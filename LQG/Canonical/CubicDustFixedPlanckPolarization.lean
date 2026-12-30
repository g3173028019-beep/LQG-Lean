import Std

namespace LQG.Canonical.CubicDustFixedPlanckPolarization

/-- Under the exact Λ=0 operator homothety, T_phys=R T and
H_phys=R H_ref while h_ref=h₀/R². The propagator phase is unchanged. -/
theorem phaseScale (R t E h₀ : Rat) (hR : R≠0) (hh : h₀≠0) :
    (R*t)*(R*E)/h₀=t*E/(h₀/R^2) := by grind

/-- The physical rest-density sandwich h_B²/(v |C|) scales inversely
as length squared, leaving dimensionless density contrast invariant. -/
theorem densityScale (R e v c : Rat) (hR : R≠0) (hv : v≠0) (hc : c≠0) :
    (R*e)^2/((R^3*v)*(R*c))=(e^2/(v*c))/R^2 := by grind

/-- A mesh-independent finite physical shear budget is obtained from
strain sized at the fourth root of the effective action: ε²=d²sqrt(h₀)/R. -/
theorem finiteBudget (R d sqrtH₀ V hdot power k : Rat) (hR : R≠0) (hk : k≠0) :
    R*(d^2*sqrtH₀/R)*(V*hdot^2*power/(4*k)) =
      d^2*sqrtH₀*V*hdot^2*power/(4*k) := by grind

/-- The true mass normalization from the two initial spin-two components
matches the integrated shear constraint. -/
theorem integratedNorm (V hdot A B k : Rat) :
    V/k*(hdot^2/4)*(A^2+B^2)= V*hdot^2*(A^2+B^2)/(4*k) := by grind

end LQG.Canonical.CubicDustFixedPlanckPolarization

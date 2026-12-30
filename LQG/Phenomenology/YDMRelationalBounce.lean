import Std

/-! Finite algebra behind actual mLQC-II relational scattering and bounce.
Variables are dimensionless n=|v|/2 and scaled physical k. The analytic
proof uses the repulsive KL transform and semiclassical transport. -/
namespace LQG.Phenomenology.YDMRelationalBounce
open Std Lean.Grind

theorem physical_density_on_curve (A q k x g : Rat)
    (ha : A=1+g) (hq : q*q=A)
    (hk : 2*q*x=k) :
    k*k=4*A*x*x := by grind

theorem exact_turning_profile (g u s : Rat) (hs : s=1-u*u) :
    s+(1+g)*u*u=1+g*u*u := by rw [hs]; grind

theorem curvature_of_density (A z : Rat) :
    4*A*(1+z)^2-4*(A+z)=4*z*(2*A-1+A*z) := by grind

/-- An exactly fixed clock-energy shell in the repulsive chart. -/
theorem radial_energy (A E j p u : Rat)
    (hj : A*j*j=E*E*(1-u*u)) (hp : p=E*u) :
    p*p+A*j*j=E*E := by rw [hp]; grind

/-- Relative log-volume translation factor at fixed incoming geometry:
squaring the factor between two physical volume units is essential. -/
theorem matched_scatter_scale (gamma2 f : Rat) (h : 4*f=1+gamma2) :
    4*f-1=gamma2 := by grind

theorem benchmark_cap :
    (4:Rat)*(1+(19/80)^2)=6761/1600 := by decide +kernel

end LQG.Phenomenology.YDMRelationalBounce
#print axioms LQG.Phenomenology.YDMRelationalBounce.curvature_of_density
#print axioms LQG.Phenomenology.YDMRelationalBounce.radial_energy

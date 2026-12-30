import Std

/-! Exact central coefficient cancellation for generic regular
positive-density collapsing dust center in the original AB model.
Analytic dynamics and the strong-curvature proof are in companion note. -/
namespace LQG.Phenomenology.ABRegularCenterEnergyTides
open Std Lean.Grind

theorem central_scalar_coefficient (a b c k s : Rat)
    (hc : c=1-b) :
    (36*b*a-6*k*s)+(6*k*s+6*c*a)=6*a*(1+5*b) := by grind

theorem central_spatial_curvature (a b c k s : Rat)
    (hc : c=1-b) :
    (k*s+2*c*a)+(6*b*a-k*s)=2*a*(1+2*b) := by grind

theorem central_energy_pressure (a b : Rat) :
    ((6*a*(1+2*b))-(6*a*(1+5*b)))/3 = -6*b*a := by grind

theorem central_focusing_margin (a b : Rat) :
    6*a*(1+2*b)+3*(-6*b*a)=6*a*(1-b) := by grind

theorem central_jacobi_power (p : Rat) (hp : p=2/3) :
    p*(p-1)=(-2/9:Rat) ∧ (1-p)*(1-p-1)=(-2/9:Rat) := by rw [hp]; decide +kernel

theorem positive_curvature_strength (a b c : Rat)
    (ha : 0<a) (hb : 0<b) (hc : c=1-b) (hb1 : b<1) :
    0< 6*a*(1+5*b) ∧ 0< 3*c*a := by
  have h1 : 0 < (6:Rat)*a := OrderedRing.mul_pos (by decide +kernel) ha
  have h2 : 0 < (5:Rat)*b := OrderedRing.mul_pos (by decide +kernel) hb
  have h3 : 0 < 1+5*b := by grind
  have h4 : 0 < c := by grind
  have h5 : 0 < (3:Rat)*c := OrderedRing.mul_pos (by decide +kernel) h4
  exact ⟨OrderedRing.mul_pos h1 h3, OrderedRing.mul_pos h5 ha⟩

end LQG.Phenomenology.ABRegularCenterEnergyTides
#print axioms LQG.Phenomenology.ABRegularCenterEnergyTides.central_scalar_coefficient
#print axioms LQG.Phenomenology.ABRegularCenterEnergyTides.central_jacobi_power

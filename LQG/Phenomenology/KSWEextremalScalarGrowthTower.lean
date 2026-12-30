import Std

/-! Finite exact coefficients for the physical extremal KSW inverse-square
throat scalar tower. Analytic eigenvalue count and near-extremal mode
convergence in the paired note. -/
namespace LQG.Phenomenology.KSWEextremalScalarGrowthTower
open Std Lean.Grind

-- At x=3/2, alpha=27/16: F''=16/9 and M² Ricci=−8/9.
theorem extremal_F_second :
    (-4:Rat)/(3/2)^3+20*(27/16)/(3/2)^6=16/9 := by decide +kernel

theorem extremal_Ricci :
    (-6:Rat)*(27/16)/(3/2)^6= -8/9 := by decide +kernel

theorem physical_throat_potential_coefficient (l xi : Rat) :
    (9:Rat)/8*((4:Rat)/9*l*(l+1)-(8:Rat)/9*xi) =
      l*(l+1)/2-xi := by grind

theorem inverse_square_deficit (l xi : Rat) :
    -(l*(l+1)/2-xi)-1/4=xi-(1/4+l*(l+1)/2) := by grind

theorem positive_deficit (l xi : Rat) (h:1/4+l*(l+1)/2<xi) :
    0<xi-l*(l+1)/2-1/4 := by grind

-- After u=sqrt(r)g(log r) on the inverse-square tail, the
-- transformed constant potential is 1/4−C.
theorem logarithmic_throat_constant (C : Rat) :
    (1/2:Rat)^2-C=1/4-C := by grind

theorem spectral_exponent_factor (logE logeta : Rat)
    (h:logE=2*logeta) : logE/2=logeta := by grind

end LQG.Phenomenology.KSWEextremalScalarGrowthTower
#print axioms LQG.Phenomenology.KSWEextremalScalarGrowthTower.extremal_F_second
#print axioms LQG.Phenomenology.KSWEextremalScalarGrowthTower.physical_throat_potential_coefficient
#print axioms LQG.Phenomenology.KSWEextremalScalarGrowthTower.inverse_square_deficit

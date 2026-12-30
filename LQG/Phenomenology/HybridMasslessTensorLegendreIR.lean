import Std

/-! Finite exact algebra for original hybrid massless-bounce tensor
zero mode and its Legendre connection/infrared scattering polynomial. -/
namespace LQG.Phenomenology.HybridMasslessTensorLegendreIR
open Std Lean.Grind

theorem hybrid_degree :
    (1/3:Rat)*(1+1/3)=4/9 := by decide +kernel

theorem hybrid_mass_coefficient (x : Rat) :
    1+x*x-4=x*x-3 := by grind

theorem legendre_connection_det (c d e q : Rat)
    (h : c*c+d*e=1) :
    -(c-d*q)^2+d*(d*q*q-2*c*q-e)= -1 := by grind

theorem legendre_slope (d z : Rat) (hz : z=3/2) :
    -z*d= -(3/2)*d := by rw [hz]

theorem hybrid_scattering_cancellation (m n b L c : Rat) :
    (m-b*L)+(b*L-m)=0 ∧
      c*(m*L+n-b*L*L+m*L)=c*(2*m*L+n-b*L*L) := by grind

theorem exact_mass_sign_at_bounce :
    ((-3:Rat)/(1:Rat)) = -3 := by decide +kernel

end LQG.Phenomenology.HybridMasslessTensorLegendreIR
#print axioms LQG.Phenomenology.HybridMasslessTensorLegendreIR.legendre_connection_det

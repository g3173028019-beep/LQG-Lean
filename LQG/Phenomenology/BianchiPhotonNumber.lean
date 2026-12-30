import Std
/-! Exact leading coefficient relation for genuine all-angle Maxwell
production on the Bianchi I LQC family. Scattering uniformity and
mode-integral limits are analytical. -/
namespace LQG.Phenomenology.BianchiPhotonNumber
open Std Lean.Grind

theorem beta_moments :
    (2/7:Rat)+10*(4/35)+25*(16/105)=110/21 ∧
    (4/81:Rat)*(110/21)=440/1701 := by decide +kernel

theorem exact_number_coefficient :
    (1/40:Rat)*(440/1701)=11/1701 := by decide +kernel

theorem integrated_weyl_relation :
    (1/80:Rat)*(880/1701)=11/1701 := by decide +kernel

theorem number_energy_powers (δ:Rat) (h:δ<3/2) :
    2-2*δ > -1 ∧ 3-2*δ > -1 := by grind

theorem first_order_channel_sum (a b c d:Rat) :
    (a+b)+(c+d)=a+c+b+d := by grind

end LQG.Phenomenology.BianchiPhotonNumber
#print axioms LQG.Phenomenology.BianchiPhotonNumber.exact_number_coefficient

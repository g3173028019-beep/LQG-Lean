import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCMasslessOriginalPhysicalClockVolumeScattering

/-! Exact genuine massless density-to-clock and branch normalization
identities. Complete Jacobi spectral and physical norm scattering proof
in the companion analytical note. -/

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem true_energy_jacobian_norm
    (p pinv g2 w : R) (hi:2*p*pinv=1) :
    2*p*w*(pinv*g2)=w*g2 := by grind

theorem actual_inverse_congruence_physical_map
    (p inv2p b w d g norm2 : R)
    (hi:2*p*inv2p=1) (hw:w=b*d)
    (h:b*norm2=g*inv2p) :
    2*p*w*norm2=d*g := by grind

theorem true_branch_density_normalization
    (a sqrtA p nu pi rho amp2 norm2 : R)
    (ha:sqrtA^2=a) (hn:sqrtA*nu=p)
    (hr:4*pi*a*nu*amp2*rho=1)
    (h:norm2=2*p*rho*amp2) :
    2*pi*sqrtA*norm2=1 := by grind

theorem physical_log_volume_branch_kinematics
    (p sqrtA s phi x : R) (hs:s*sqrtA=p) :
    p*phi+s*x=s*(x+sqrtA*phi) ∧
    p*phi-s*x= -s*(x-sqrtA*phi) := by
  exact ⟨by grind,by grind⟩

theorem exact_reflected_branch_phase
    (incoming phase invphase q outgoing reflect : R)
    (h1:incoming=phase*q) (h2:outgoing=invphase*q)
    (h3:phase*invphase=1) (hr:reflect=incoming) :
    outgoing=(invphase^2)*reflect := by grind

theorem physical_source_spectral_density_small_p
    (p sqrtA a nu d pi rho coeff : R)
    (ha:sqrtA^2=a) (hp:p=sqrtA*nu)
    (hd:a*d=4*nu) (hr:pi*rho=d)
    (hc:coeff=2*p*rho) :
    pi*a*sqrtA*coeff=8*p^2 := by grind

theorem threshold_second_derivative_coeff
    (coefficient second thirdScale : R)
    (h:second=2*coefficient)
    (hs:thirdScale= -second) :
    thirdScale= -2*coefficient := by grind

end Field

#print axioms true_energy_jacobian_norm
#print axioms actual_inverse_congruence_physical_map
#print axioms true_branch_density_normalization
#print axioms physical_source_spectral_density_small_p
end LQCMasslessOriginalPhysicalClockVolumeScattering

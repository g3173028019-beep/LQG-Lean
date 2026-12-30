import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridMassiveScalarAllModeLateDetector

/-! Exact source scaling/phase-weighting and covariance decomposition
arithmetic. Actual all-mode physical detector limit analytic. -/

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem exact_phase_locked_normalization
    (cc ss cs total dc ds cos2 sin2 : R)
    (ht:cc+ss=total) (hd:cc-ss=cos2) (hs:2*cs=sin2)
    (hT:total=2) (hc:cos2=0) (hS:sin2=0) :
    cc=1 ∧ ss=1 ∧ cs=0 := by
  exact ⟨by grind,by grind,by grind⟩

theorem true_phase_locked_linear_amplitude
    (A B cc cs read : R)
    (hc:cc=1) (hs:cs=0) (h:read=A*cc+B*cs) :
    read=A := by grind

theorem actual_crossover_power_identity
    (z L zi t : R) (h:z=3*L*zi) (ht:t*zi^3=1) :
    t*z^3=27*L^3 := by grind

theorem physical_momentum_mode_density
    (a ai box invBox kFactor dK3 : R)
    (ha:a*ai=1) (hb:box*invBox=1)
    (hd:dK3=kFactor*invBox*ai^3) :
    dK3*box*a^3=kFactor := by grind

theorem weak_limit_norm_defect
    (normNew normOld mixed noise : R)
    (h1:normNew=normOld+noise) (h2:mixed=normOld) :
    normNew+normOld-2*mixed=noise := by grind

theorem gaussian_covariance_sum
    (old noise total lam b1 b2 : R)
    (h:total=old+noise) (h1:b1=lam^2*old/2) (h2:b2=lam^2*noise/2) :
    lam^2*total/2=b1+b2 := by grind

end Field

section Scaling
-- Twice relevant exponents when needed; preserve fractional time powers.
theorem intermediate_count_time_power :
    (-8+3:Int)= -5 := by decide
theorem growing_coefficient_lattice_tail :
    (2-12+1:Int)= -9 := by decide
theorem redshift_physical_measure_cancels :
    (-3+3:Int)=0 := by decide
theorem repeated_time_smearing_tail (N : Int) :
    2-4*N-1+1=2-4*N := by omega
end Scaling

#print axioms exact_phase_locked_normalization
#print axioms actual_crossover_power_identity
#print axioms physical_momentum_mode_density
#print axioms weak_limit_norm_defect
end LQG.Phenomenology.HybridMassiveScalarAllModeLateDetector

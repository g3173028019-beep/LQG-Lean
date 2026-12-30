import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridMassiveScalarPhysicalResolutionCurvatureNoise

/-! Finite real-harmonic covariance, summation-by-parts and actual
massive curvature detector normalization algebra. The complete physical
all-mode limits are analytic in the accompanying derivation. -/

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem equal_window_real_mode_pair
    (c1 s1 c2 s2 norm2 r re1 re2 : R)
    (h1:r=c1*c2+s1*s2) :
    norm2*c1*c2+norm2*s1*s2=norm2*r := by grind

theorem residual_covariance_decomposition
    (L1 L2 N11 N12 N22 a b : R) :
    (a*L1+b*L2)^2+(a^2*N11+2*a*b*N12+b^2*N22)
      =a^2*(L1^2+N11)+2*a*b*(L1*L2+N12)+b^2*(L2^2+N22) := by grind

theorem lattice_phase_shift_scalar
    (S shift phase invphase Gdiff : R)
    (hphase:phase*invphase=1)
    (hshift:shift=invphase*S) (hd:Gdiff=S-shift) :
    Gdiff=(1-invphase)*S := by grind

theorem normalized_curvature_leading_profile
    (D Di H u chi d dInv value : R)
    (hD:D*Di=1) (hH:H=2/3)
    (hu:u=D*chi) (hd:d=D^2) (hi:d*dInv=1)
    (hv:value=H*u*dInv) :
    value=2*Di*chi/3 := by grind

theorem true_curvature_noise_prefactor
    (D Di G pi c : R)
    (hi:D*Di=1) (h:3*pi*G*D^2=1)
    (hc:c=2*Di/3) :
    3*c^2=4*pi*G := by grind

theorem compensated_spatial_shape
    (mean A noise observed : R) (hmean:mean=0) (ho:observed=mean*A+noise) :
    observed=noise := by grind

end Field

#print axioms residual_covariance_decomposition
#print axioms normalized_curvature_leading_profile
#print axioms true_curvature_noise_prefactor
end LQG.Phenomenology.HybridMassiveScalarPhysicalResolutionCurvatureNoise

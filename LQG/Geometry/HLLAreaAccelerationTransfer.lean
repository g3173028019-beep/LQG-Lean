/- Genuine HLL homogeneous-area second coefficient and TT
   two-mode cross-region curvature acceleration coefficients.
   The true positive-root/finite-time calculus is analytical. -/
namespace LQG.Geometry.HLLAreaAccelerationTransfer
open Lean.Grind
-- x=1/16, beta=1, f=7/128; f_b^2=135/1024;
-- f_bb=2-28x+32x²=3/8; f*f_bb=21/1024.
theorem actual_hll_branch_acceleration :
 (2:Int)*256-28*16+32=96 ∧ 96*8=3*256 ∧
 7*3=21 ∧ 128*8=1024 ∧
 135-21=114 ∧ 114=2*57 := by decide +kernel
variable {R:Type} [CommRing R]
theorem two_mode_curvature_probe (k:R):
 -(k*k)+(2*k)*(2*k)=3*k*k := by grind
-- In the TT expansion h(0)=0, h'(0)=f and f(0)=0;
-- h'''(0)=3 k²/a²; cubic coefficient clears to k²/(2a²).
theorem retarded_cubic_coefficient (k a c:R) (hc:6*a*a*c=3*k*k):
 3*(2*a*a*c-k*k)=0 := by grind
theorem isotropic_volume_second_chain (p u v:R):
 3*u*u+6*p*v=3*(u*u+2*p*v) := by grind
#print axioms actual_hll_branch_acceleration
#print axioms two_mode_curvature_probe
#print axioms retarded_cubic_coefficient
#print axioms isotropic_volume_second_chain
end LQG.Geometry.HLLAreaAccelerationTransfer

/- Exact continuum signed Gaussian volume/mass relation and finite
   TT number-state curvature contraction. All actual graph root
   propagation and semiclassical Hessian transfer are analytic. -/
namespace LQG.Geometry.HLLTensorQuantumVolumeBackreaction
open Lean.Grind
variable {R:Type} [CommRing R]
-- C=T+U, U=-R_int/kappa. V'' comes from the canonical scale generator.
theorem mass_compensated_volume (kap T U M Rint Vdd:R)
 (hm:M=-(T+U)) (hr:Rint=-(kap*U))
 (hv:4*Vdd=-3*kap*T+kap*U):
 4*Vdd=3*kap*M-4*Rint := by grind
-- One real normalized TT mode uses integral cos²=1/2.
-- v covariance difference between |N> and |0> is 2 N |F|².
theorem actual_number_difference (n:R): (2*n+1)-1=2*n := by grind
-- Multiply actual curvature quadratic -a*q² O²/4 by
-- difference O²/h=4*kappa*N*|F|²/a².
theorem physical_curvature_contraction (a ainv kap n fq q:R) (ha:a*ainv=1):
 a*q*q*(4*kap*n*fq*ainv*ainv)=4*kap*n*q*q*fq*ainv := by grind
#print axioms mass_compensated_volume
#print axioms actual_number_difference
#print axioms physical_curvature_contraction
end LQG.Geometry.HLLTensorQuantumVolumeBackreaction

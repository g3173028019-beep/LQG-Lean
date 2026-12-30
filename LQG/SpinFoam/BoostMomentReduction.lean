import LQG.SpinFoam.BoostRadialIdentities
import LQG.SpinFoam.AlignedWedgeAsymptotic

/-! All fixed magnetic distances from the forward pole of the higher-spin
boost are polynomial moments of a *single* exact normalized half-line
density. This fixes both the oscillatory phase and the Jacobian b^{−k−1}. -/
namespace LQG.SpinFoam.Magnetic
open Complex Set MeasureTheory Laplace
noncomputable section

theorem midpoint_reduced (γ r:ℝ)(n:ℕ){t:ℝ}(ht:0≤t):
 weight γ r n t=oscillation γ (2*r) n*reduced (radialParam (2*r)) γ n (Real.exp (2*r)*t):=by
  let X:=boostX r t;let Y:=boostY r t
  have er:=exponential_factor γ (2*r) (Real.log X) (Real.log Y) n
  rw [weight,logXY r ht,size_XY,sqrt_log_exp _ _ (boostX_pos r ht) (boostY_pos r ht) n,ofReal_mul (boostX r t) (boostY r t)]
  unfold Laplace.oscillation reduced phase amp
  change Complex.exp (↑(γ*((n:ℝ)/2)*(2*r+Real.log Y-Real.log X))*I)/((X:ℂ)*↑Y*Complex.exp ((n:ℂ)*↑((Real.log X+Real.log Y)/2)))=
     Complex.exp (↑(γ*((n:ℝ)/2)*(2*r))*I)*(Complex.exp ((n:ℂ)*((↑(-(Real.log X+Real.log Y)/2):ℂ)+↑(γ*(Real.log Y-Real.log X)/2)*I))*(↑((X*Y)⁻¹):ℂ))
  rw [ofReal_inv,ofReal_mul X Y,div_eq_mul_inv,mul_inv_rev,←mul_assoc,er,mul_assoc]

def weightedReduced (a γ:ℝ)(n k:ℕ)(t:ℝ):ℂ:=(t:ℂ)^k*reduced a γ n t
theorem transfer_moment (γ r:ℝ)(n k:ℕ):
   magneticTransfer γ r n k = oscillation γ (2*r) n*(((n:ℂ)+1)*(n.choose k:ℂ))*
     ((Real.exp (2*r):ℂ)⁻¹)^(k+1)*
     ∫t in Ioi (0:ℝ),weightedReduced (radialParam (2*r)) γ n k t:=by
  let b:=Real.exp (2*r);let a:=radialParam (2*r);let O:=oscillation γ (2*r) n
  have hb:0<b:=Real.exp_pos _;have B:(b:ℂ)≠0:=ofReal_ne_zero.mpr hb.ne'
  have pt(t:ℝ)(ht:0≤t):magIntegrand γ r n k t=(O*(n.choose k:ℂ)*(b:ℂ)⁻¹^k)*weightedReduced a γ n k (b*t):=by
    rw [magIntegrand,midpoint_reduced γ r n ht,weightedReduced,ofReal_mul,mul_pow,inv_pow];dsimp only [b,a,O] at *;field_simp
  rw [magneticTransfer,integral_congr_ae (Filter.Eventually.mono (ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi) (fun t h=>pt t (le_of_lt h))),
    integral_const_mul,integral_comp_mul_left_Ioi _ 0 hb,mul_zero,Complex.real_smul,ofReal_inv,pow_succ]
  change _ =O*_*_*_;ring

#print axioms midpoint_reduced
#print axioms transfer_moment
end
end LQG.SpinFoam.Magnetic

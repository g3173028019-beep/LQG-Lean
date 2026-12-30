import LQG.SpinFoam.PolarCaps

/-! Full polar localization bound for every true diagonal magnetic boost
coefficient, with constants uniform in the spin dimension and in γ. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Set
noncomputable section

theorem pole_integrable {n k:ℕ}(hk:k≤n){b:ℝ}(hb:1≤b):
   IntegrableOn (poleLow b n k) (Ioi 0) ∧ IntegrableOn (poleHigh b n k) (Ioi 0):=by
  have I:IntegrableOn (standardBeta n k) (Ioi 0):=by
    have e:betaKernel k (n-k)=standardBeta n k:=by funext t;simp [betaKernel,standardBeta,show k+(n-k)=n by omega]
    rw [←e];exact (magnetic_beta_integral k (n-k)).1
  have bp:0<b:=by linarith
  constructor
  · apply I.mono'
    · apply Measurable.aestronglyMeasurable;unfold poleLow;fun_prop
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      have ht':0<t:=ht
      unfold poleLow standardBeta;rw [Real.norm_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_left (pow_nonneg ht'.le _) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg (sub_nonneg.mpr hb) ht'.le]) _
  · apply I.mono'
    · apply Measurable.aestronglyMeasurable;unfold poleHigh;fun_prop
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      have ht':0<t:=ht
      unfold poleHigh standardBeta;rw [Real.norm_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_left (pow_nonneg ht'.le _) (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _

theorem transfer_polar_bound (γ r:ℝ){n k:ℕ}(hk:k≤n):
   ‖magneticTransfer γ r n k‖ ≤ ((poleScale (separation r))⁻¹)^(k+1)+((poleScale (separation r))⁻¹)^(n-k+1):=by
  let c:=separation r;let b:=poleScale c;let W:ℝ:=(n.choose k:ℝ)
  have hc:0≤c:=sep_nonneg r
  have hb:1≤b:=poleScale_ge hc;have bp:0<b:=by linarith
  have pt(t:ℝ)(ht:0≤t):‖magIntegrand γ r n k t‖≤W*(poleLow b n k t+poleHigh b n k t):=by
    have P:=productSize_pos hc ht;have sP:0<Real.sqrt (productSize c t):=Real.sqrt_pos.mpr P
    have den: productSize c t*(Real.sqrt (productSize c t))^n=(Real.sqrt (productSize c t))^(n+2):=by
      rw [pow_add,Real.sq_sqrt P.le,mul_comm]
    have mag:‖magIntegrand γ r n k t‖=W*(t^k/(Real.sqrt (productSize c t))^(n+2)):=by
      simp only [magIntegrand,norm_mul,norm_pow,norm_real,norm_natCast,Real.norm_of_nonneg ht,weight,norm_div,
        norm_exp_ofReal_mul_I,norm_mul,norm_real,norm_pow]
      rw [Real.norm_of_nonneg P.le,Real.norm_of_nonneg sP.le];change (1/(productSize c t*Real.sqrt (productSize c t)^n))*W*t^k=_
      rw [den];ring
    rw [mag];apply mul_le_mul_of_nonneg_left _ (by dsimp [W];positivity)
    have lo:0≤poleLow b n k t:=by unfold poleLow;positivity
    have hi:0≤poleHigh b n k t:=by unfold poleHigh;positivity
    by_cases low:t≤1
    · apply le_trans _ (le_add_of_nonneg_right hi)
      unfold poleLow;exact div_le_div_of_nonneg_left (pow_nonneg ht _) (by positivity)
          (pow_le_pow_left₀ (by positivity) (cap_factor_low hc ht low) _)
    · apply le_trans _ (le_add_of_nonneg_left lo)
      unfold poleHigh;exact div_le_div_of_nonneg_left (pow_nonneg ht _) (by positivity)
          (pow_le_pow_left₀ (by positivity) (cap_factor_high hc (le_of_not_ge low)) _)
  obtain ⟨iL,iH⟩:=pole_integrable hk hb
  have H:=integral_mono_ae (mag_integrable γ r hk).norm ((iL.add iH).const_mul W) (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact pt t (le_of_lt ht))
  have Z:‖(n:ℂ)+1‖=(n:ℝ)+1:=by rw [show (n:ℂ)+1=↑((n:ℝ)+1) by norm_cast,norm_real,Real.norm_of_nonneg (by positivity)]
  rw [magneticTransfer,norm_mul,Z]
  apply (mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans H) (by positivity : (0:ℝ)≤n+1)).trans_eq
  change ((n:ℝ)+1)*(∫t in Ioi (0:ℝ),W*(poleLow b n k t+poleHigh b n k t))=_
  rw [integral_const_mul,integral_add iL iH,scaled_low b bp,scaled_high b bp hk,←add_mul]
  have B:((n:ℝ)+1)*W*(∫t in Ioi (0:ℝ),standardBeta n k t)=1:=radial_magnetic_norm hk
  calc _ = (b⁻¹^(k+1)+b⁻¹^(n-k+1))*(((n:ℝ)+1)*W*(∫t in Ioi (0:ℝ),standardBeta n k t)):=by ring
       _ = _ :=by rw [B,mul_one]

#print axioms transfer_polar_bound
end
end LQG.SpinFoam.Magnetic

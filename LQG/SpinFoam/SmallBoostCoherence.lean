import LQG.SpinFoam.MagneticPolarLocalization
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Uniform *lower* bound in all minimal-K weights on the shrinking
R=O(1/sqrt(n)) identity layer. The first result uses positivity at γ=0;
it does not infer a lower bound from a modulus upper estimate. -/
namespace LQG.SpinFoam.Magnetic
open Real Complex MeasureTheory Set Finset
noncomputable section

def positiveMode (r:ℝ)(n k:ℕ)(t:ℝ):ℝ:=
   (n.choose k:ℝ)*t^k/(Real.sqrt (productSize (separation r) t))^(n+2)

theorem zero_mode_real (r:ℝ)(n k:ℕ){t:ℝ}(ht:0≤t):
    magIntegrand 0 r n k t=↑(positiveMode r n k t):=by
  have P:=productSize_pos (sep_nonneg r) ht
  have e:productSize (separation r) t*(Real.sqrt (productSize (separation r) t))^n=
      (Real.sqrt (productSize (separation r) t))^(n+2):=by rw [pow_add,Real.sq_sqrt P.le,mul_comm]
  simp only [magIntegrand,weight,zero_mul,ofReal_zero,Complex.exp_zero,positiveMode,ofReal_div,ofReal_mul,ofReal_pow,ofReal_natCast]
  rw [←Complex.ofReal_pow,←Complex.ofReal_mul,e,Complex.ofReal_pow];ring

theorem squeeze_size (r:ℝ){t:ℝ}(ht:0≤t):
    Real.sqrt (productSize (separation r) t)≤(1+t)*Real.cosh r:=by
  have p:0≤(1+t)*Real.cosh r:=mul_nonneg (by linarith) (Real.cosh_pos _).le
  apply (Real.sqrt_le_iff).mpr ⟨p,?_⟩
  have a:0≤(t-1)^2*Real.sinh r^2:=mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have e:Real.cosh r^2=1+Real.sinh r^2:=by linarith [Real.cosh_sq_sub_sinh_sq r]
  simp only [productSize,separation,Real.cosh_two_mul,mul_pow,e];nlinarith

theorem real_mode_lower(γr:ℝ)(n k:ℕ){t:ℝ}(ht:0≤t):
  ((Real.cosh γr)^(n+2))⁻¹*((n.choose k:ℝ)*standardBeta n k t) ≤ positiveMode γr n k t:=by
  have e:0<Real.sqrt (productSize (separation γr) t):=Real.sqrt_pos.mpr (productSize_pos (sep_nonneg _) ht)
  have b:=pow_le_pow_left₀ e.le (squeeze_size γr ht) (n+2)
  unfold positiveMode standardBeta
  have h:=div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg (n.choose k)) (pow_nonneg ht k)) (pow_pos e _) b
  apply le_trans _ h;apply le_of_eq;simp only [mul_pow,div_eq_mul_inv,mul_inv_rev];ring

theorem all_weights_coherent(r:ℝ){n k:ℕ}(hk:k≤n):
    ((Real.cosh r)^(n+2))⁻¹ ≤ ‖magneticTransfer 0 r n k‖:=by
  let w(t:ℝ):=positiveMode r n k t
  have pt:magIntegrand 0 r n k=ᵐ[volume.restrict (Ioi (0:ℝ))] fun t=>(w t:ℂ):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht;exact zero_mode_real r n k ht.le
  have wi:IntegrableOn w (Ioi 0):=by
    exact (((mag_integrable 0 r hk).congr pt).re)
  have bi:IntegrableOn (standardBeta n k) (Ioi 0):=by
    have eq:standardBeta n k=betaKernel k (n-k):=by funext t;simp only [standardBeta,betaKernel,show k+(n-k)=n by omega]
    rw [eq];exact (magnetic_beta_integral k (n-k)).1
  let C:=((Real.cosh r)^(n+2))⁻¹
  have A:=(integral_mono_ae ((bi.const_mul (n.choose k:ℝ)).const_mul C) wi (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht;exact real_mode_lower r n k ht.le))
  simp only [integral_const_mul] at A
  have E:(n:ℝ)+1≥0:=by positivity
  have H:=mul_le_mul_of_nonneg_left A E
  have normed:=radial_magnetic_norm hk
  have eq:((n:ℝ)+1)*(C*((n.choose k:ℝ)*(∫t in Ioi (0:ℝ),standardBeta n k t)))=C:=by
    unfold standardBeta;linear_combination C*normed
  rw [eq] at H
  rw [magneticTransfer,integral_congr_ae pt,integral_complex_ofReal (f:=w),norm_mul,show (n:ℂ)+1=↑((n:ℝ)+1) by norm_cast,Complex.norm_real,Real.norm_of_nonneg E,Complex.norm_real]
  exact H.trans (mul_le_mul_of_nonneg_left (le_abs_self _) E)

theorem identity_layer(γr:ℝ){n k:ℕ}(hk:k≤n)(small:((n:ℝ)+2)*γr^2≤1):
   Real.exp (-1/2) ≤ ‖magneticTransfer 0 γr n k‖:=by
  apply le_trans _ (all_weights_coherent γr hk)
  rw [show (-1/2:ℝ)= -(1/2) by ring,Real.exp_neg]
  apply (inv_le_inv₀ (Real.exp_pos _) (pow_pos (Real.cosh_pos _) _)).mpr
  have C:=pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq γr) (n+2)
  rw [←Real.exp_nat_mul] at C
  apply C.trans;apply Real.exp_le_exp.mpr;push_cast;nlinarith

#print axioms all_weights_coherent
#print axioms identity_layer
end
end LQG.SpinFoam.Magnetic

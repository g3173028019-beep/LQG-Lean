import LQG.SpinFoam.MagneticSchatten

/-! Exponential suppression of the magnetic bulk at any fixed nonzero
rapidity. The two projective pole charts contribute distinct geometric
tails b^{−k−1} and b^{−(n−k)−1}; no bound on the Immirzi phase is needed. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Set
noncomputable section

def poleScale (c:ℝ):ℝ:=Real.sqrt (4+c)-1
theorem poleScale_ge {c:ℝ}(hc:0≤c):1≤poleScale c:=by
  unfold poleScale;have H:=Real.sq_sqrt (show 0≤4+c by linarith)
  nlinarith [Real.sqrt_nonneg (4+c)]
theorem poleScale_gt {c:ℝ}(hc:0<c):1<poleScale c:=by
  unfold poleScale;have H:=Real.sq_sqrt (show 0≤4+c by linarith)
  nlinarith [Real.sqrt_nonneg (4+c)]
theorem cap_factor_low {c t:ℝ}(hc:0≤c)(ht:0≤t)(h:t≤1):
    1+poleScale c*t ≤ Real.sqrt (productSize c t):=by
  let b:=poleScale c
  have bg:1≤b:=poleScale_ge hc
  have eq:(b+1)^2=4+c:=by dsimp [b,poleScale];rw [sub_add_cancel,Real.sq_sqrt (by linarith)]
  have t0:0≤t*(1-t):=mul_nonneg ht (sub_nonneg.mpr h)
  have p0:0≤b^2-1:=by nlinarith
  have q: (1+b*t)^2≤productSize c t:=by unfold productSize;nlinarith [mul_nonneg p0 t0,congrArg (·*t) eq]
  exact (Real.le_sqrt (by positivity) (productSize_pos hc ht).le).mpr q
theorem cap_factor_high {c t:ℝ}(hc:0≤c)(h:1≤t):
    poleScale c+t ≤ Real.sqrt (productSize c t):=by
  let b:=poleScale c;have bg:1≤b:=poleScale_ge hc;have t0:0≤t:=by linarith
  have eq:(b+1)^2=4+c:=by dsimp [b,poleScale];rw [sub_add_cancel,Real.sq_sqrt (by linarith)]
  have p0:0≤b^2-1:=by nlinarith
  have q: (b+t)^2≤productSize c t:=by unfold productSize;nlinarith [mul_nonneg p0 (sub_nonneg.mpr h),congrArg (·*t) eq]
  exact (Real.le_sqrt (by linarith) (productSize_pos hc t0).le).mpr q

def poleLow(b:ℝ)(n k:ℕ)(t:ℝ):ℝ:=t^k/(1+b*t)^(n+2)
def poleHigh(b:ℝ)(n k:ℕ)(t:ℝ):ℝ:=t^k/(b+t)^(n+2)
def standardBeta(n k:ℕ)(t:ℝ):ℝ:=t^k/(1+t)^(n+2)
theorem scaled_low (b:ℝ)(hb:0<b)(n k:ℕ):
 (∫t in Ioi (0:ℝ),poleLow b n k t)=(b⁻¹)^(k+1)*(∫t in Ioi (0:ℝ),standardBeta n k t):=by
  have K(t:ℝ):poleLow b n k t=(b⁻¹)^k*standardBeta n k (b*t):=by
    unfold poleLow standardBeta;rw [mul_pow,inv_pow];field_simp [hb.ne']
  simp_rw [K,integral_const_mul]
  rw [integral_comp_mul_left_Ioi _ 0 hb,mul_zero,smul_eq_mul,pow_succ];ring
theorem scaled_high (b:ℝ)(hb:0<b){n k:ℕ}(hk:k≤n):
 (∫t in Ioi (0:ℝ),poleHigh b n k t)=(b⁻¹)^(n-k+1)*(∫t in Ioi (0:ℝ),standardBeta n k t):=by
  have K(t:ℝ):poleHigh b n k (b*t)=(b⁻¹)^(n-k+2)*standardBeta n k t:=by
    unfold poleHigh standardBeta
    rw [show b+b*t=b*(1+t) by ring,mul_pow,mul_pow,show n+2=(n-k+2)+k by omega,pow_add b,inv_pow]
    field_simp [hb.ne']
  have I:=integral_comp_mul_left_Ioi' (poleHigh b n k) 0 hb
  rw [mul_zero,smul_eq_mul] at I
  rw [←I];simp_rw [K,integral_const_mul]
  rw [show n-k+2=n-k+1+1 by omega,pow_succ];field_simp [hb.ne'] <;>ring

#print axioms cap_factor_low
#print axioms scaled_high
end
end LQG.SpinFoam.Magnetic

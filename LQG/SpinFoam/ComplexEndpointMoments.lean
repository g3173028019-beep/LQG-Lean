import LQG.SpinFoam.WedgeLaplaceIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! The endpoint Laplace moments at a genuinely complex Lorentzian Hessian
slope. The damping Re(s)<0 is used on the whole positive half-line. -/
namespace LQG.SpinFoam.Laplace
open Complex MeasureTheory Set Filter
open scoped Topology
noncomputable section

def expMoment (s:ℂ)(k:ℕ)(x:ℝ):ℂ:=(x:ℂ)^k*Complex.exp (s*x)
theorem expMoment_norm (s:ℂ)(k:ℕ){x:ℝ}(hx:0≤x):
 ‖expMoment s k x‖=x^k*Real.exp (s.re*x):=by simp [expMoment,norm_mul,norm_pow,norm_real,Real.norm_of_nonneg hx,Complex.norm_exp]

theorem expMoment_integrable {s:ℂ}(hs:s.re<0)(k:ℕ):IntegrableOn (expMoment s k) (Ioi 0):=by
  have H:=integrableOn_rpow_mul_exp_neg_mul_rpow (s:=(k:ℝ)) (p:=1) (b:=-s.re) (by linarith [Nat.cast_nonneg (α:=ℝ) k]) zero_lt_one (neg_pos.mpr hs)
  apply H.mono'
  · apply Measurable.aestronglyMeasurable;unfold expMoment;fun_prop
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
    simp [expMoment_norm _ _ (le_of_lt hx)]
theorem expMoment_zero {s:ℂ}(hs:s.re<0)(k:ℕ):Tendsto (expMoment s k) atTop (𝓝 0):=by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have H:=tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) (-s.re) (neg_pos.mpr hs)
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
  simp [expMoment_norm _ _ hx]

theorem complex_laplace_moment {s:ℂ}(hs:s.re<0)(k:ℕ):
    (∫x in Ioi (0:ℝ),expMoment s k x)=(k.factorial:ℂ)/(-s)^(k+1):=by
  have sn:s≠0:=fun h=>by rw [h] at hs;norm_num at hs
  induction k with
  | zero=>simpa [expMoment,div_eq_mul_inv] using integral_exp_mul_complex_Ioi hs 0
  | succ k ih=>
    let F:=expMoment s (k+1)
    let d(x:ℝ):ℂ:=((k:ℂ)+1)*expMoment s k x+s*F x
    have der(x:ℝ)(_hx:x∈Ici (0:ℝ)):HasDerivAt F (d x) x:=by
      have dc:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 x:=by simpa using (hasDerivAt_id' x).ofReal_comp
      have du:HasDerivAt (fun t:ℝ=>(t:ℂ)^(k+1)) (((k:ℂ)+1)*(x:ℂ)^k) x:=by simpa [Pi.pow_def] using dc.pow (k+1)
      have dv: HasDerivAt (fun t:ℝ=>Complex.exp (s*t)) (Complex.exp (s*x)*s) x:=by simpa using (dc.const_mul s).cexp
      apply (du.mul dv).congr_deriv
      dsimp [d,F,expMoment];ring
    have hi:IntegrableOn d (Ioi 0):=((expMoment_integrable hs k).const_mul _).add ((expMoment_integrable hs (k+1)).const_mul _)
    have R:=integral_Ioi_of_hasDerivAt_of_tendsto' der hi (expMoment_zero hs (k+1))
    change (∫x in Ioi (0:ℝ),((k:ℂ)+1)*expMoment s k x+s*expMoment s (k+1) x)=0-expMoment s (k+1) 0 at R
    rw [integral_add ((expMoment_integrable hs k).const_mul _) ((expMoment_integrable hs (k+1)).const_mul _),integral_const_mul,integral_const_mul,ih] at R
    rw [show expMoment s (k+1) 0=0 by simp [expMoment],sub_zero] at R
    rw [Nat.factorial_succ, Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    field_simp [sn] at R ⊢
    linear_combination -R

#print axioms complex_laplace_moment
end
end LQG.SpinFoam.Laplace

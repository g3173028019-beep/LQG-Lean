import LQG.Phenomenology.SolvableClockKGWeight

/-! # Retarded unit-impulse response for the normalized minimal volume
The dimensionless sine propagator is the solution with zero initial
displacement and unit velocity at that site. Its time derivative gives
the cosine propagator computed from the same spectral measure. The
physical unscaled impulse response has the additional factor 1/κ. -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open Real Complex Filter Set MeasureTheory
open LQG.Phenomenology.SpectralDomain
open scoped Topology
noncomputable section

def sineProfile (s:ℝ):ℝ:=let q:=Real.exp (-s);8*q*(1-q)/(1+q)^3

theorem real_d_clock (s:ℝ):HasDerivAt (fun t=>(kgResponse t).re) (-(clockAmp s).im) s:=by
  simpa only [Function.comp_def,Complex.reCLM_apply,Complex.I_mul_re] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (kg_derivative s)

theorem imag_d_clock (s:ℝ):HasDerivAt (fun t=>(kgResponse t).im) ((clockAmp s).re) s:=by
  simpa only [Function.comp_def,Complex.imCLM_apply,Complex.I_mul_im] using
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (kg_derivative s)

theorem impulse_deriv (s:ℝ):HasDerivAt sineProfile (realProfile (Real.exp (-s))) s:=by
  let q:=Real.exp (-s)
  have dneg:HasDerivAt (fun t:ℝ=>-t) (-1) s:=(hasDerivAt_id s).neg
  have dc:HasDerivAt (fun t:ℝ=>Real.exp (-t)) (-q) s:=by simpa only [q,mul_neg_one] using dneg.exp
  have h:1+q≠0:=by dsimp [q];positivity
  have hh:=(((dc.const_mul 8).mul ((hasDerivAt_const s (1:ℝ)).sub dc)).div (((hasDerivAt_const s (1:ℝ)).add dc).pow 3) (pow_ne_zero _ h))
  apply hh.congr_deriv;change _=realProfile q
  simp only [Pi.sub_apply,Pi.add_apply,Pi.pow_apply,Pi.mul_apply];rw [show Real.exp (-s)=q by rfl]
  unfold realProfile;field_simp [h];ring

theorem exact_sine_propagator (s:ℝ):(kgResponse s).im=sineProfile s:=by
  have hzero:kgResponse 0=(∫k in Ioi (0:ℝ),kgWeight k:ℝ):=by
    rw [kgResponse,←integral_complex_ofReal];apply setIntegral_congr_fun measurableSet_Ioi
    intro k _;simp [kgChannel,branch]
  have H:=eq_of_fderiv_eq (𝕜:=ℝ) (f:=fun t=>(kgResponse t).im) (g:=sineProfile)
    (fun t=>(imag_d_clock t).differentiableAt) (fun t=>(impulse_deriv t).differentiableAt)
    (fun t=>by rw [(imag_d_clock t).hasFDerivAt.fderiv,(impulse_deriv t).hasFDerivAt.fderiv,exact_past_future])
    0 (by simp [hzero,sineProfile])
  exact congrFun H s

theorem causal_response (s:ℝ)(hs:0<s):0<(kgResponse s).im:=by
  rw [exact_sine_propagator];unfold sineProfile
  have h:Real.exp (-s)<1:=Real.exp_lt_one_iff.mpr (by linarith)
  positivity [sub_pos.mpr h]

theorem late_impulse:Tendsto (fun s:ℝ=>Real.exp s*(kgResponse s).im) atTop (𝓝 8):=by
  let F:=fun q:ℝ=>8*(1-q)/(1+q)^3
  have h:Tendsto (fun s:ℝ=>F (Real.exp (-s))) atTop (𝓝 (F 0)):=
    (show ContinuousAt F 0 by unfold F;fun_prop (disch:=norm_num)).tendsto.comp (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have he(t:ℝ):Real.exp t*Real.exp (-t)=1:=by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  simpa only [show F 0=8 by norm_num [F]] using h.congr (fun t=>by
    rw [exact_sine_propagator];unfold F sineProfile;linear_combination (-(8*(1-Real.exp (-t))/(1+Real.exp (-t))^3))*(he t))

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.exact_sine_propagator
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.late_impulse

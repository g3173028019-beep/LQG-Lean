import LQG.Phenomenology.SolvableClockFilteredSpectral

/-! # Twice differentiating actual Jacobi-filtered wave rows
Each finite volume polynomial P has an exact wave identity:
∂ₛ² Im∫P(k²)w(k)e^{isk}/k = −Im∫(k²P(k²))w(k)e^{isk}/k.
Both differentiations are justified across the whole physical spectrum. -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.SpectralDomain LQG.Phenomenology.SolvableProb
open Real Complex Filter Set MeasureTheory Polynomial
open scoped Topology
noncomputable section

theorem x_line (p:ℝ[X]){k:ℝ}(hk:0<k)(s:ℝ):lineW (X*p) s k=(k:ℂ)*lineU p s k:=by
  unfold lineW lineU modal kgChannel kgWeight;rw [eval_mul,eval_X];push_cast
  field_simp [show (k:ℂ)≠0 by exact_mod_cast hk.ne']

theorem wave_d (p:ℝ[X])(s:ℝ):HasDerivAt (waveKernel p) (I*schKernel p s) s:=by
  have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=lineW p) (F':=fun u k=>I*lineU p u k)
    (μ:=volume.restrict (Ioi (0:ℝ))) (bound:=fun k=>‖modal p k*(k:ℂ)^0*(firstWeight k:ℂ)‖) (s:=univ) (x₀:=s) (by simp)
    (Eventually.of_forall fun t=>(wave_int p t).aestronglyMeasurable) (wave_int p s)
    (((unitary_int p s).const_mul I).aestronglyMeasurable) (by
      apply Eventually.of_forall;intro k t _
      simp only [lineU,norm_mul,Complex.norm_I,one_mul,unit_branch,mul_one,pow_zero];exact le_rfl)
    (differentiated_weight p 0) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      intro t _;apply ((kg_differentiated hk t).const_mul (modal p k)).congr_deriv
      unfold differentiated lineU;ring)
  apply h.2.congr_deriv;rw [schKernel,←integral_const_mul]

theorem unitary_d (p:ℝ[X])(s:ℝ):HasDerivAt (schKernel p) (I*waveKernel (X*p) s) s:=by
  have h:=hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=lineU p) (F':=fun u k=>I*lineW (X*p) u k)
    (μ:=volume.restrict (Ioi (0:ℝ))) (bound:=fun k=>‖modal p k*(k:ℂ)^1*(firstWeight k:ℂ)‖) (s:=univ) (x₀:=s) (by simp)
    (Eventually.of_forall fun t=>(unitary_int p t).aestronglyMeasurable) (unitary_int p s)
    (((wave_int (X*p) s).const_mul I).aestronglyMeasurable) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      intro t _;rw [x_line p hk];simp only [lineU,norm_mul,Complex.norm_I,one_mul,unit_branch,mul_one,pow_one];nlinarith)
    (differentiated_weight p 1) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      intro t _;rw [x_line p hk]
      have hd:=((((hasDerivAt_id (t:ℂ)).const_mul I).mul_const (k:ℂ)).cexp.comp_ofReal)
      apply ((hd.const_mul (firstWeight k:ℂ)).const_mul (modal p k)).congr_deriv
      unfold lineU branch;simp only [id_eq];ring)
  apply h.2.congr_deriv;rw [waveKernel,←integral_const_mul]

def sineMode (p:ℝ[X])(s:ℝ):ℝ:=(waveKernel p s).im

theorem sine_deriv (p:ℝ[X])(s:ℝ):HasDerivAt (sineMode p) (schKernel p s).re s:=by
  apply ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (wave_d p s))).congr_deriv
  simp only [Complex.imCLM_apply,Complex.I_mul_im]

theorem sine_equation (p:ℝ[X])(s:ℝ):deriv (deriv (sineMode p)) s= -sineMode (X*p) s:=by
  rw [show deriv (sineMode p)=fun u=>(schKernel p u).re from funext fun u=>(sine_deriv p u).deriv]
  have h:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (unitary_d p s)
  exact h.deriv.trans (by simp only [Complex.reCLM_apply,Complex.I_mul_re];rfl)

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.sine_equation

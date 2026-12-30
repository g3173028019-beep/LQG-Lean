import LQG.Phenomenology.SolvableClockAllMomentum

/-! # No nonzero physical state has positive volume moments at two distinct times
In the chosen ε=0 sLQC sector, let c,d be the exceptional-time and later
volume amplitudes of the *same* positive-frequency state. Their only
input is the published spectral L² resolution for the two amplitudes
and the actual clock phase. The two moment orders need not be equal.
No finite-volume support or nonvanishing low-momentum seed is required. -/
namespace LQG.Phenomenology.ClockReturn.Dirichlet
open Complex Metric Set Filter MeasureTheory
open scoped Topology ENNReal
noncomputable section

def clockMultiply (s:ℝ)(f:ℂ→ℂ)(z:ℂ):ℂ:=Complex.exp (I*s*z)*f z
def phaseR (s x:ℝ):ℂ:=Complex.exp (I*s*x)

theorem full_representative {a:ℝ}{c:ℕ→ℂ}{f:ℂ→ℂ}(ha:0<a)(hc:FinMoment a c)(hf:SpectralResolution c f):
    ∀ᵐ x:ℝ,0<x→spectrum c x=f x:=by
  obtain ⟨ns,hns,hx⟩:=(tendstoInMeasure_of_tendsto_eLpNorm (by norm_num:(2:ℝ≥0∞)≠0) hf).exists_seq_tendsto_ae'
  filter_upwards [ae_positive hx] with x H;intro hpos
  exact tendsto_nhds_unique (((all_real_energy ha hc x).2.hasSum.tendsto_sum_nat).comp hns) (H hpos)

private theorem analytic_match {d:ℝ}{f g:ℝ→ℂ}(hd:0<d)(hf:AnalyticOnNhd ℝ f univ)(hg:AnalyticOnNhd ℝ g univ)
    (he:∀ᵐ x:ℝ,0<x→x<d→f x=g x):∀x,f x=g x:=by
  have h:EqOn f g univ:=by
    apply hf.eqOn_of_preconnected_of_mem_closure hg isPreconnected_univ (mem_univ (0:ℝ))
    apply Metric.mem_closure_iff.mpr;intro e hep
    let v:=min d e
    have hv:0<v:=lt_min hd hep
    have hv':volume (Ioo (0:ℝ) v)≠0:=by rw [Real.volume_Ioo,sub_zero];exact (ENNReal.ofReal_pos.mpr hv).ne'
    obtain ⟨x,hx,H⟩:=((frequently_ae_mem_iff.mpr hv').and_eventually he).exists
    refine ⟨x,⟨H hx.1 (hx.2.trans_le (min_le_left _ _)),hx.1.ne'⟩,?_⟩
    rw [dist_zero_left,Real.norm_eq_abs,abs_of_pos hx.1];exact hx.2.trans_le (min_le_right _ _)
  exact fun x=>h (mem_univ x)

private theorem phase_analytic (s:ℝ):AnalyticOnNhd ℝ (phaseR s) univ:=by
  intro x _
  have h:AnalyticAt ℂ (fun z:ℂ=>Complex.exp (I*s*z)) (x:ℂ):=by fun_prop
  exact h.restrictScalars.comp (ofRealCLM.analyticAt _)

theorem phase_asymmetry {s x:ℝ}(hs:s≠0)(hx:0<x)(hpi:x<Real.pi/|s|):
    phaseR s (-x)≠phaseR s x:=by
  have h1:|s*x|<Real.pi:=by simpa [abs_mul,abs_of_pos hx,mul_comm] using (lt_div_iff₀ (abs_pos.mpr hs)).mp hpi
  have h2:0 < |Real.sin (s*x)|:=by
    rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi h1.le]
    exact Real.sin_pos_of_pos_of_lt_pi (abs_pos.mpr (mul_ne_zero hs hx.ne')) h1
  have hi (y:ℝ):(phaseR s y).im=Real.sin (s*y):=by
    unfold phaseR;rw [show I*(s:ℂ)*(y:ℂ)=((s*y:ℝ):ℂ)*I by push_cast;ring,Complex.exp_ofReal_mul_I_im]
  intro h
  have he:=congrArg Complex.im h;rw [hi,hi,mul_neg,Real.sin_neg] at he
  exact (abs_pos.mp h2) (by linarith)

theorem two_moments_force_zero {s a b:ℝ}{c d:ℕ→ℂ}{f:ℂ→ℂ}
    (hs:s≠0)(ha:0<a)(hb:0<b)(hc:FinMoment a c)(hd:FinMoment b d)
    (h0:SpectralResolution c f)(h1:SpectralResolution d (clockMultiply s f)):
    (fun x:ℝ=>f (x:ℂ))=ᵐ[physicalMeasure] 0:=by
  have hu:=real_analytic_energy ha hc
  have hv:=real_analytic_energy hb hd
  have hre:=full_representative ha hc h0
  have hphase:∀x:ℝ,spectrum d x=phaseR s x*spectrum c x:=by
    apply analytic_match (d:=1) (by norm_num) hv ((phase_analytic s).mul hu)
    filter_upwards [hre,full_representative hb hd h1] with x X Y
    intro hx _;rw [X hx];exact Y hx
  have band:0<Real.pi/|s|:=div_pos Real.pi_pos (abs_pos.mpr hs)
  have hzero:∀x:ℝ,spectrum c x=0:=by
    apply analytic_match band hu analyticOnNhd_const
    exact Eventually.of_forall fun x hx hsmall=>by
      have h:=hphase (-x)
      rw [Complex.ofReal_neg,spectral_even,spectral_even] at h
      exact (mul_eq_mul_right_iff.mp (h.symm.trans (hphase x))).resolve_left (phase_asymmetry hs hx hsmall)
  apply (withDensity_absolutelyContinuous _ _).ae_le
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [hre] with x h;intro hx
  exact (h hx).symm.trans (hzero x)

theorem unique_finite_moment_time {s a b:ℝ}{c d:ℕ→ℂ}{f:ℂ→ℂ}
    (hs:s≠0)(ha:0<a)(hb:0<b)(hstate:¬(fun x:ℝ=>f (x:ℂ))=ᵐ[physicalMeasure] 0)
    (h0:SpectralResolution c f)(h1:SpectralResolution d (clockMultiply s f))(hc:FinMoment a c):
    ¬FinMoment b d:=fun hd=>hstate (two_moments_force_zero hs ha hb hc hd h0 h1)

end
end LQG.Phenomenology.ClockReturn.Dirichlet
#print axioms LQG.Phenomenology.ClockReturn.Dirichlet.unique_finite_moment_time

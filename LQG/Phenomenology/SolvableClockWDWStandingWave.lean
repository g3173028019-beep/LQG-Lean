import LQG.Phenomenology.SolvableClockWDWReadout
import LQG.Phenomenology.SolvableClockSineInversion
import LQG.Phenomenology.SolvableClockGeneratorFar

/-! # Actual fixed-positive-momentum WDW standing wave, including its phase
Recover the generalized eigenmode of Θ at N by half-line Fourier inversion
of the exact scalar-time retarded quantum response. Its two oscillatory
log-volume asymptotes have equal amplitude; their phase is fixed by an
Euler Gamma value, not a high-k stationary-phase approximation. -/
namespace LQG.Phenomenology.ClockReturn.WDW
open LQG.Phenomenology.ClockReturn.Poisson LQG.Phenomenology.ClockReturn.Front LQG.Phenomenology.ClockReturn.Quadrature LQG.Phenomenology.ClockReturn.Site LQG.Phenomenology.DensityWeyl LQG.Phenomenology.SpectralDomain Real Filter Set MeasureTheory Polynomial
open scoped Topology
noncomputable section

private theorem odd_integrable {f:ℝ→ℝ}(h:IntegrableOn f (Ioi 0))(o:∀x,f (-x)= -f x):Integrable f:=by
  have hL:IntegrableOn f (Iic 0):=by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m:MeasurableEmbedding (fun x:ℝ=> -x):=(Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff];simp only [Function.comp_def,neg_preimage,neg_Iic,neg_zero,o]
    exact (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h).neg
  simpa only [Iic_union_Ioi,integrableOn_univ] using hL.union h

def spectralRow (n:ℕ)(k:ℝ):ℝ:=(statePoly n).eval (k^2)*kgWeight k

theorem row_reconstructed (n:ℕ){k:ℝ}(hk:0<k):
    spectralRow n k=(2/π)*sineIntegral (responseSite n) k:=by
  have fo(x:ℝ):spectralRow n (-x)= -spectralRow n x:=by simp [spectralRow,kgWeight,firstWeight,mul_neg];ring
  have fi:IntegrableOn (spectralRow n) (Ioi 0):=by
    apply (wave_int (statePoly n) 0).re.congr
    exact Eventually.of_forall (fun x=>by simp [lineW,modal,kgChannel,branch,spectralRow])
  apply sine_inversion (odd_integrable fi fo) (odd_integrable (absolute_response _) (impulse_odd n)) fo (impulse_odd n)
  · intro s;rw [responseSite,sine_filtered,sineIntegral];apply setIntegral_congr_fun measurableSet_Ioi;intro t _
    dsimp only;simp only [spectralRow,kgWeight,filteredSin,spectralSin];ring
  · unfold spectralRow kgWeight firstWeight;fun_prop (disch:=positivity [Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hk)])

theorem finite_phase_identity (n:ℕ){k:ℝ}(hk:0<k):
    (π/4)*siteWeight n*spectralRow n k=(branch (centerTime n) k*demodulate n k).im:=by
  rw [←phase_unwind]
  have gi:IntegrableOn (fun t:ℝ=>((siteWeight n/2*responseSite n t:ℝ):ℂ)*branch t k) (Ioi 0):=by
    have H:=((absolute_response n).const_mul (siteWeight n/2)).norm
    apply H.mono' (by apply Measurable.aestronglyMeasurable;apply Measurable.mul;exact (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (impulse_cont _).measurable));unfold branch;fun_prop)
    apply Eventually.of_forall;intro t;rw [norm_mul,LQG.Phenomenology.SolvableProb.unit_branch,mul_one,Complex.norm_real]
  change _=RCLike.im (∫t in Ioi (0:ℝ),((siteWeight n/2*responseSite n t:ℝ):ℂ)*branch t k)
  rw [←integral_im gi,row_reconstructed n hk,sineIntegral]
  have eq:(∫t in Ioi (0:ℝ),RCLike.im (((siteWeight n/2*responseSite n t:ℝ):ℂ)*branch t k))=
      (siteWeight n/2)*(∫t in Ioi (0:ℝ),responseSite n t*Real.sin (k*t)):=by
    rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi;intro t _;dsimp only
    simp [branch,Complex.mul_re,Complex.mul_im,Complex.exp_im,mul_comm t k];ring
  rw [eq];field_simp [pi_ne_zero];ring

theorem standing_wave {k:ℝ}(hk:0<k):
    Tendsto (fun n=>(π/4)*siteWeight n*spectralRow n k-
      (branch (centerTime n) k*Complex.Gamma (1-Complex.I*(k:ℂ))).im) atTop (𝓝 0):=by
  have H':=(actual_demodulate k).sub_const (Complex.Gamma (1-Complex.I*(k:ℂ)));rw [sub_self] at H'
  have H:=tendsto_zero_iff_norm_tendsto_zero.mp H'
  apply squeeze_zero_norm _ H;intro n
  rw [finite_phase_identity n hk,←Complex.sub_im,←mul_sub,Real.norm_eq_abs]
  exact (Complex.abs_im_le_norm _).trans (by rw [norm_mul,LQG.Phenomenology.SolvableProb.unit_branch,one_mul])

end
end LQG.Phenomenology.ClockReturn.WDW
#print axioms LQG.Phenomenology.ClockReturn.WDW.standing_wave

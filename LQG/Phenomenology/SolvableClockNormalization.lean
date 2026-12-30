import LQG.Phenomenology.SolvableClockReturnSeries

/-! # Normalization, unitarity bound, and absolutely convergent return series
The exact positive-volume line weight integrates to one after both
parity folds. Majorization is uniform in time; a finite clock phase
therefore cannot create probability above one or spoil convergence. -/
namespace LQG.Phenomenology.ClockReturn
open Real Complex Filter Set MeasureTheory
open scoped Topology BigOperators
noncomputable section

theorem kernel_bound (s:ℝ)(n:ℕ):‖kernelTerm s n‖≤oddTerm n/π^4:=by
  have hh:ladder n≤‖frequency n s‖:=by rw [←freq_re n s];exact Complex.re_le_norm _
  have h0:=ladder_pos n
  have hx:0<2*(n:ℝ)+1:=by positivity
  change ‖1/frequency n s^4‖≤_
  rw [norm_div,norm_one,norm_pow]
  calc _≤1/ladder n^4:=one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le hh _)
       _=_:=by unfold ladder oddTerm;rw [mul_pow,div_mul_eq_div_div];ring

theorem summed_kernel (s:ℝ):Summable (kernelTerm s):=by
  apply (odd_sum.summable.div_const (π^4)).of_norm_bounded;exact kernel_bound s

theorem zero_time:clockAmp 0=1:=by
  have he (n:ℕ):kernelTerm 0 n=(((oddTerm n/π^4):ℝ):ℂ):=by
    unfold kernelTerm frequency ladder oddTerm;simp only [ofReal_zero,mul_zero,sub_zero]
    push_cast;rw [mul_pow,div_mul_eq_div_div];ring
  rw [clock_series];simp_rw [he]
  rw [←Complex.ofReal_tsum,tsum_div_const,odd_sum.tsum_eq];push_cast;field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero]

theorem amplitude_at_most_one (s:ℝ):‖clockAmp s‖≤1:=by
  rw [clock_series,norm_mul,Complex.norm_ofNat]
  have hs:Summable (fun n=>‖kernelTerm s n‖):=(summed_kernel s).norm
  have h:=hs.tsum_le_tsum (kernel_bound s) (odd_sum.summable.div_const _)
  rw [tsum_div_const,odd_sum.tsum_eq] at h
  have hn:‖∑'n:ℕ,kernelTerm s n‖≤π^4/96/π^4:=(norm_tsum_le_tsum_norm hs).trans h
  calc _≤96*(π^4/96/π^4):=by gcongr
       _=1:=by field_simp [pi_ne_zero]

theorem clock_integral (s:ℝ):clockAmp s=∫k in Ioi (0:ℝ),(firstWeight k:ℂ)*Complex.exp (I*(s:ℂ)*k):=by
  unfold clockAmp;rw [←integral_const_mul];apply integral_congr_ae
  filter_upwards [] with k;ring

end
end LQG.Phenomenology.ClockReturn
#print axioms LQG.Phenomenology.ClockReturn.zero_time
#print axioms LQG.Phenomenology.ClockReturn.amplitude_at_most_one

import LQG.Phenomenology.SolvableClockTwoVolume

/-! # Relative volume phase changes the decay exponent of an actual measurement
Both parity-even states put 8/17 and 9/17 at the same first two positive
volumes initially. Measuring the first volume after positive-frequency
evolution gives inequivalent sixth and tenth powers of scalar clock time. -/
namespace LQG.Phenomenology.ClockReturn
open Real Complex Filter
open scoped Topology
noncomputable section

def arrivalProb (σ s:ℝ):ℝ:=‖pairAmp σ s‖^2

theorem cancelling_amplitude:Tendsto (fun s:ℝ=>(s:ℂ)^5*pairAmp (-1) s) atTop
    (𝓝 ((ratio:ℂ)*(192*I/(π:ℂ)))):=by
  apply (second_moment_tail.const_mul (ratio:ℂ)).congr';filter_upwards [] with s
  rw [measured_pair_amplitude];push_cast;ring

theorem reinforcing_amplitude:Tendsto (fun s:ℝ=>(s:ℂ)^3*pairAmp 1 s) atTop
    (𝓝 ((ratio:ℂ)*(-64*I/(π:ℂ)))):=by
  have h:= ((signed_amplitude.const_mul (4:ℂ)).sub second_moment_subleading).const_mul (ratio:ℂ)
  rw [show (ratio:ℂ)*(4*(-16*I/(π:ℂ))-0)=(ratio:ℂ)*(-64*I/(π:ℂ)) by ring] at h
  apply h.congr';filter_upwards [] with s
  rw [measured_pair_amplitude];push_cast;ring

theorem prob_of_amp {σ:ℝ}{c:ℂ}{p:ℕ}(h:Tendsto (fun s:ℝ=>(s:ℂ)^p*pairAmp σ s) atTop (𝓝 c)):
    Tendsto (fun s:ℝ=>s^(p*2)*arrivalProb σ s) atTop (𝓝 (‖c‖^2)):=by
  apply (h.norm.pow 2).congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,mul_pow,pow_mul];rfl

theorem norm_of_signal (r:ℝ):‖(ratio:ℂ)*((r:ℂ)*I/(π:ℂ))‖^2=(2/17)*r^2/π^2:=by
  rw [norm_mul,norm_div,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,div_pow,sq_abs,sq_abs,sq_abs,weight_squares.1];ring

theorem dark_and_bright_probabilities:
    Tendsto (fun s:ℝ=>s^10*arrivalProb (-1) s) atTop (𝓝 (73728/(17*π^2))) ∧
    Tendsto (fun s:ℝ=>s^6*arrivalProb 1 s) atTop (𝓝 (8192/(17*π^2))):=by
  have hd:=prob_of_amp cancelling_amplitude
  have hb:=prob_of_amp reinforcing_amplitude
  have cd:=norm_of_signal 192
  have cb:=norm_of_signal (-64);push_cast at cd cb
  rw [cd] at hd;rw [cb] at hb
  constructor
  · convert hd using 2;ring
  · convert hb using 2;ring

theorem relative_late_time:Tendsto (fun s:ℝ=>s^4*arrivalProb (-1) s/arrivalProb 1 s) atTop (𝓝 9):=by
  have hz:(8192:ℝ)/(17*π^2)≠0:=by positivity
  have h:=dark_and_bright_probabilities.1.div dark_and_bright_probabilities.2 hz
  rw [show (73728:ℝ)/(17*π^2)/(8192/(17*π^2))=9 by field_simp [pi_ne_zero];ring] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  simp only [Pi.div_apply]
  by_cases hb:arrivalProb 1 s=0
  · simp [hb]
  · field_simp [hs.ne',hb] <;> ring

end
end LQG.Phenomenology.ClockReturn
#print axioms LQG.Phenomenology.ClockReturn.dark_and_bright_probabilities
#print axioms LQG.Phenomenology.ClockReturn.relative_late_time

import LQG.Phenomenology.SolvableClockSinePropagation
import LQG.Phenomenology.SolvableClockLargeTime
import Mathlib.Analysis.Calculus.LHopital

/-! # Physical comparison of two orientation-symmetric propagators
For fixed minimal physical volume at each end, two-frequency
Newton–Wigner readout and the relativistically weighted Hadamard
readout do not have the same asymptotic power. With s=κΔφ the
dimensionful latter is (1/κ) Re kgResponse under δ(p²−Θ). -/
namespace LQG.Phenomenology.ClockReturn.Quadrature
open Real Complex Filter Set MeasureTheory
open LQG.Phenomenology.SpectralDomain LQG.Phenomenology.SolvableProb
open scoped Topology
noncomputable section

theorem kg_late_zero:Tendsto kgResponse atTop (𝓝 0):=by
  let f:ℝ→ℂ:=(Ioi (0:ℝ)).indicator (fun k=>(kgWeight k:ℂ))
  have hf (s:ℝ):kgResponse s=linearAmp f s:=by
    unfold kgResponse linearAmp;rw [←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae;apply Eventually.of_forall;intro k
    by_cases hk:k∈Ioi (0:ℝ)
    · simp [f,hk,kgChannel]
    · simp [f,hk]
  exact (linear_both f).1.congr fun s=>(hf s).symm

theorem imag_scaled:Tendsto (fun s:ℝ=>s^3*(clockAmp s).im) atTop (𝓝 (-16/π)):=by
  have H:=Complex.continuous_im.continuousAt.tendsto.comp signed_amplitude
  have hc:((-16:ℂ)*I/(π:ℂ)).im= -16/π:=by simp [Complex.mul_im]
  rw [hc] at H;apply H.congr;intro s
  change ((s:ℂ)^3*(clockAmp s)).im=_;rw [←Complex.ofReal_pow];simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]

theorem hadamard_tail:Tendsto (fun s:ℝ=>s^2*(kgResponse s).re) atTop (𝓝 (-8/π)):=by
  have dd {s:ℝ}(h:0<s):HasDerivAt (fun t:ℝ=>1/t^2) (-2/s^3) s:=by
    apply ((hasDerivAt_const s (1:ℝ)).div ((hasDerivAt_id s).pow 2) (pow_ne_zero _ h.ne')).congr_deriv
    simp only [Pi.pow_apply,id_eq];field_simp [h.ne'];ring
  have hR:Tendsto (fun s:ℝ=>(-(clockAmp s).im)/(-2/s^3)) atTop (𝓝 (-8/π)):=by
    apply ((show -16/π / 2= -8/π by ring) ▸ imag_scaled.div_const 2).congr
    intro s;rw [div_div_eq_mul_div];ring
  have hn:Tendsto (fun s:ℝ=>(kgResponse s).re) atTop (𝓝 0):=by simpa only [Function.comp_def,Complex.zero_re] using Complex.continuous_re.continuousAt.tendsto.comp kg_late_zero
  have hd:Tendsto (fun s:ℝ=>1/s^2) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : (2:ℕ)≠0))
  have H:=HasDerivAt.lhopital_zero_atTop (Eventually.of_forall real_d_clock) ((eventually_gt_atTop (0:ℝ)).mono (fun _ ht=>dd ht))
    ((eventually_gt_atTop (0:ℝ)).mono (fun s hs=>div_ne_zero (by norm_num : (-2:ℝ)≠0) (pow_ne_zero 3 hs.ne'))) hn hd hR
  apply H.congr;intro s;change (kgResponse s).re/(1/s^2)=s^2*(kgResponse s).re;rw [div_div_eq_mul_div];ring

end
end LQG.Phenomenology.ClockReturn.Quadrature
#print axioms LQG.Phenomenology.ClockReturn.Quadrature.hadamard_tail

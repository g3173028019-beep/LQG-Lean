import LQG.Phenomenology.SolvableClockTailSum

/-! # Minimal-volume return probability in massless scalar clock time
For Craig's normalized first positive parity-folded volume preparation, the
long-time probability decays like 256/(π²s⁶), where s=√(12πG)Δφ. A phase,
the density operator, and a translation of the initial state would give
different observables. Here we use the positive √Θ propagator. -/
namespace LQG.Phenomenology.ClockReturn
open Real Complex Filter Finset
open scoped Topology BigOperators ComplexConjugate
noncomputable section

def spacing (s:ℝ):ℝ:=2*π/s
def returnProb (s:ℝ):ℝ:=‖clockAmp s‖^2

theorem scaled_channel {s:ℝ}(hs:0<s)(n:ℕ):sampled (spacing s) n=
    ((spacing s:ℂ)*(s:ℂ)^4)*kernelTerm s n:=by
  have hh:frequency n s=(s:ℂ)*pole (grid (spacing s) n+spacing s/2):=by
    unfold frequency ladder pole grid spacing;push_cast
    field_simp [show (s:ℂ)≠0 by exact_mod_cast hs.ne']
  unfold sampled line kernelTerm;rw [hh,mul_pow]
  have hu:=pole_ne (grid (spacing s) n+spacing s/2)
  simp only [inv_pow]
  field_simp [show (s:ℂ)≠0 by exact_mod_cast hs.ne',hu]

theorem sum_scaling {s:ℝ}(hs:0<s):(s:ℂ)^3*clockAmp s=
    (48/(π:ℂ))*(∑'n:ℕ,sampled (spacing s) n):=by
  simp_rw [scaled_channel hs,tsum_mul_left,clock_series]
  unfold spacing;push_cast
  field_simp [show (s:ℂ)≠0 by exact_mod_cast hs.ne',show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero];ring

theorem scaled_error {s:ℝ}(hs:2*π≤s):‖(s:ℂ)^3*clockAmp s - (-16*I/(π:ℂ))‖≤1536/s:=by
  have h0:0<s:=lt_of_lt_of_le (by positivity : 0<2*π) hs
  have hh:0<spacing s:=by unfold spacing;positivity
  have h1:spacing s≤1:=by unfold spacing;apply (div_le_iff₀ h0).mpr;simpa using hs
  have hsum:Summable (sampled (spacing s)):=by
    rw [show sampled (spacing s)=fun n=>((spacing s:ℂ)*(s:ℂ)^4)*kernelTerm s n from funext (scaled_channel h0)]
    exact (summed_kernel s).mul_left _
  have h:=uniform_tail hh h1 hsum
  rw [sum_scaling h0,show (48/(π:ℂ))*(∑'n:ℕ,sampled (spacing s) n) - (-16*I/(π:ℂ))=
        (48/(π:ℂ))*((∑'n:ℕ,sampled (spacing s) n)+I/3) by ring,norm_mul,norm_div,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  calc _ ≤ (48/π)*(16*spacing s) := mul_le_mul_of_nonneg_left h (by positivity)
       _ = _ := by unfold spacing;field_simp [pi_ne_zero,h0.ne'] <;> ring

theorem signed_amplitude:Tendsto (fun s:ℝ=>(s:ℂ)^3*clockAmp s) atTop (𝓝 (-16*I/(π:ℂ))):=by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have bound:Tendsto (fun s:ℝ=>1536/s) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  apply squeeze_zero' (Eventually.of_forall (fun _=>dist_nonneg)) _ bound
  filter_upwards [eventually_ge_atTop (2*π)] with s hs
  rw [dist_eq_norm];exact scaled_error hs

theorem long_time_volume_return:Tendsto (fun s:ℝ=>s^6*returnProb s) atTop (𝓝 (256/π^2)):=by
  have h:=signed_amplitude.norm.pow 2
  have c:‖(-16:ℂ)*I/(π:ℂ)‖^2=256/π^2:=by
    rw [norm_div,norm_mul,norm_neg,Complex.norm_ofNat,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,div_pow];norm_num
  rw [c] at h
  apply h.congr';filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs];unfold returnProb;ring

end
end LQG.Phenomenology.ClockReturn
#print axioms LQG.Phenomenology.ClockReturn.signed_amplitude
#print axioms LQG.Phenomenology.ClockReturn.long_time_volume_return

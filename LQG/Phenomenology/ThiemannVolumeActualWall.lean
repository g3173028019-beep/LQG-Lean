import LQG.Phenomenology.ThiemannVolumeGlobalField
import LQG.Phenomenology.ThiemannVolumePositiveFourier

/-! # The divergence holds for the explicit Haar Fourier amplitudes themselves
No unidentified sequence or local-reconstruction hypothesis. The only
physical identifications are the source's chosen ordering and physical
dk spectral representation. -/
namespace LQG.Phenomenology.ThiemannQuantum
open LQG.Phenomenology.FlatFLRW MeasureTheory Real Complex Filter Set
open scoped Topology ComplexConjugate
noncomputable section
local instance :Fact (0<Real.pi):=⟨Real.pi_pos⟩

theorem cchar_angle (b:ℝ):cchar (b:BCircle)=Real.cos (2*b):=by
  have h:=congrArg Complex.re (plane_pair 0 b)
  rw [AddCircle.fourier_neg] at h
  simp only [Complex.add_re,Complex.conj_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
  change (AddCircle.fourier 1 (b:BCircle)).re=_
  simp only [Nat.cast_zero,zero_add,TRFourier.harmonic,mul_one] at h
  linarith

theorem inside_regular (M:Model)(out:Bool)(t:ℝ):Real.sin (physicalB M out t)≠0:=by
  unfold physicalB;rw [Real.sin_add,Real.sin_pi_div_two,Real.cos_pi_div_two,one_mul,zero_mul,add_zero,Real.cos_arctan]
  positivity

theorem cchar_ne_one {b:ℝ}(h:Real.sin b≠0):cchar (b:BCircle)≠1:=by
  rw [cchar_angle,Real.cos_two_mul'];have a:=Real.sin_sq_add_cos_sq b
  intro e;have z:Real.sin b^2=0:=by linarith
  exact pow_ne_zero 2 h z

theorem radius_angle (M:Model){b:ℝ}(h:Real.sin b≠0):cotRadius M (b:BCircle)=|Real.cot b|/M.γ:=by
  rw [cotRadius,cchar_angle]
  have v:(1+Real.cos (2*b))/(1-Real.cos (2*b))=Real.cot b^2:=by
    rw [Real.cos_two_mul',Real.cot_eq_cos_div_sin]
    have z:=Real.sin_sq_add_cos_sq b
    have h1:1-(Real.cos b^2-Real.sin b^2)=2*Real.sin b^2:=by linarith
    have h2:1+(Real.cos b^2-Real.sin b^2)=2*Real.cos b^2:=by linarith
    rw [h1,h2];field_simp [h]
  rw [v,Real.sqrt_sq_eq_abs]

theorem exact_wall_chart (M:Model)(b s:ℝ)(out:Bool){t:ℝ}(ht:0≤t)(hu:out=true ∨ t<wall):
    globalField M b s (physicalB M out t:BCircle)=bandProfile b out s t:=by
  rw [globalField,radius_angle M (inside_regular M out t),cot_physicalB]
  have hp:0<wall:=by unfold wall;positivity
  cases out
  · have hu:t<wall:=hu.resolve_left (by decide)
    have c:0≤Real.cos t:=Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hu.le⟩
    simp only [Bool.false_eq_true,ite_false,innerY,wall,Real.sin_sub,Real.sin_pi_div_two,Real.cos_pi_div_two,one_mul,zero_mul,sub_zero,abs_mul,abs_neg,abs_of_pos M.γ_pos,abs_of_nonneg c,mul_div_cancel_left₀ _ M.γ_pos.ne']
    rw [glued,if_pos (Real.cos_le_one _)]
    have a:Real.arcsin (Real.cos t)=wall-t:=by
      have z:Real.sin (wall-t)=Real.cos t:=by simp [wall,Real.sin_sub]
      rw [←z,Real.arcsin_sin];all_goals unfold wall at * <;> linarith [Real.pi_pos]
    rw [a,sub_sub_cancel]
  · simp only [ite_true,outerY,add_sub_cancel_left,abs_mul,abs_neg,abs_of_pos M.γ_pos,abs_of_pos (Real.cosh_pos t),mul_div_cancel_left₀ _ M.γ_pos.ne']
    by_cases z:t=0
    · subst t;simp [glued,wall,equal_traces]
    · rw [glued,if_neg (not_le.mpr (Real.one_lt_cosh.mpr z)),max_eq_right (Real.one_le_cosh _),Real.arcosh_cosh ht]

def regularSet:Set BCircle:={z | cchar z≠1}
theorem regular_open:IsOpen regularSet:=isOpen_ne_fun cchar_cont continuous_const
theorem global_cont_regular (M:Model)(b s:ℝ):ContinuousOn (globalField M b s) regularSet:=by
  apply (gluing_cont b s).comp_continuousOn
  unfold cotRadius
  apply ContinuousOn.div_const
  apply Real.continuous_sqrt.comp_continuousOn
  apply (continuous_const.add cchar_cont).continuousOn.div (continuous_const.sub cchar_cont).continuousOn
  intro z hz;exact sub_ne_zero.mpr (Ne.symm hz)

theorem true_fourier_volume_mean (M:Model)(b s:ℝ)(hs:s=0 ∨ trClock s 1≠1):
    ¬volumeMeanFinite (actualTape (globalField M b s)):=by
  let F:=globalField M b s
  have pulseNZ:pulse s≠0:=by rcases hs with rfl|k;rw [pulse_zero_clock];exact one_ne_zero;exact pulse_nonzero k
  intro h
  have e:=synthesis_ae (global_L2 M b s) (all_coeff_summable (global_even M b s) h)
  have localEq:EqOn (synthesis F) F regularSet:=MeasureTheory.Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae e) regular_open (synthesis F).continuous.continuousOn (global_cont_regular M b s)
  have a(out:Bool){t:ℝ}(ht:0≤t)(hu:t<wall):coeff F 0+volumeWave (actualTape F) (physicalB M out t)=bandProfile b out s t:=by
    rw [←synthesis_values (global_even M b s) h]
    apply (localEq (cchar_ne_one (inside_regular M out t))).trans;exact exact_wall_chart M b s out ht (Or.inr hu)
  apply absent_finite_mean (M:=M) (b:=b) (s:=s) pulseNZ _ h
  intro out
  have wp:0<wall:=by unfold wall;positivity
  have h0:=a out (t:=0) le_rfl wp
  rw [show physicalB M out 0=wallB M by cases out <;> simp [physicalB,wallB]] at h0
  filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds wp).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))] with t ht hu
  rw [←a out (show 0<t from ht).le hu,←h0];abel

end
end LQG.Phenomenology.ThiemannQuantum
#print axioms LQG.Phenomenology.ThiemannQuantum.true_fourier_volume_mean

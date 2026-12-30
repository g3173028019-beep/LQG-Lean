import LQG.Phenomenology.QuantumDensityVolumeInterference

/-! # A phase-sensitive, finite-resolution density detector
For the two smallest positive oriented sLQC volumes and real relative
phase ±1, the actual line shapes have different interior nodes. A
nonnegative detector of arbitrary continuous response supported within
distance δ of the plus-state node obeys a finite-width contrast bound;
this is not the vacuous comparison of singleton probabilities. -/
namespace LQG.Phenomenology.DensityVolume
open LQG.Phenomenology.QuantumDensity LQG.Phenomenology.DensityFlux
open Complex Real Set MeasureTheory
open scoped Topology InnerProductSpace
noncomputable section

def firstFilter (s:ℝ):C(ℝ,ℝ):=halfAmp • (poly 0+s • poly 1)
def phaseShape (s x:ℝ):ℝ:=(1+s*((1/2-x)/hopping 0))^2/2*profile x
def node:ℝ:=1/2+hopping 0
def readout (s:ℝ)(f:C(ℝ,ℝ)):ℝ:=(inner ℂ (phasePair 0 (s:ℂ)) (transfer f (phasePair 0 (s:ℂ)))).re

theorem filter_state (s:ℝ):prepared (firstFilter s)=phasePair 0 (s:ℂ):=by
  unfold prepared firstFilter;rw [map_smul,map_add,map_smul]
  change halfAmp • (transfer (poly 0) (eye 0)+s • transfer (poly 1) (eye 0))=_
  rw [site_preparation,site_preparation];simp [phasePair,barePair]

theorem first_response (s:ℝ)(f:C(ℝ,ℝ)):readout s f=∫x:ℝ,f x*phaseShape s x:=by
  have H:=packet_observable (firstFilter s) 0 f
  rw [packet,show prepared 0=0 by simp [prepared],smul_zero,add_zero,filter_state] at H
  apply H.trans;apply integral_congr_ae;filter_upwards [] with x
  simp only [firstFilter,smul_apply,add_apply,smul_eq_mul]
  change f x*((halfAmp*(1+s*((hopping 0)⁻¹*middle x)))^2+0^2)*profile x=_
  rw [mul_pow,half_square,middle_value];unfold phaseShape;ring

theorem root_and_bright:0<node ∧ node<1 ∧ phaseShape 1 node=0 ∧ phaseShape (-1) node=2*profile node ∧ 0<profile node:=by
  have h:=hopping_square 0;norm_num at h
  have ha:=hopping_pos 0
  have hn:0<node ∧ node<1:=by unfold node;constructor <;> nlinarith
  refine ⟨hn.1,hn.2,?_,?_,?_⟩
  · unfold phaseShape node;field_simp [ha.ne'];ring
  · unfold phaseShape node;field_simp [ha.ne'];ring
  · rw [profile_inside hn.1 hn.2];exact line_strictly_positive hn.1 hn.2

theorem contrast_point {x δ:ℝ}(_hδ:0≤δ)(h₂:δ≤2*hopping 0)(hw:|x-node|≤δ):
    (2*hopping 0-δ)^2*phaseShape 1 x≤δ^2*phaseShape (-1) x:=by
  let a:=hopping 0;let d:=x-node
  have ha:0<a:=hopping_pos 0
  have hl:0≤2*a-δ:=sub_nonneg.mpr h₂
  have hd:-δ≤d ∧ d≤δ:=abs_le.mp hw
  have h1:d^2≤δ^2:=sq_le_sq' hd.1 hd.2
  have h2:(2*a-δ)^2≤(2*a+d)^2:=by apply pow_le_pow_left₀ hl; linarith [hd.1]
  have bound:(2*a-δ)^2*d^2≤δ^2*(2*a+d)^2:=calc
    _≤(2*a-δ)^2*δ^2:=mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    _=δ^2*(2*a-δ)^2:=mul_comm _ _
    _≤_:=mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
  have hp:phaseShape 1 x=d^2*(profile x/(2*a^2)):=by unfold phaseShape d node a;field_simp [(hopping_pos 0).ne'];ring
  have hm:phaseShape (-1) x=(2*a+d)^2*(profile x/(2*a^2)):=by unfold phaseShape d node a;field_simp [(hopping_pos 0).ne'];ring
  rw [hp,hm,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right bound (div_nonneg (profile_nonnegative _) (by positivity))

theorem response_integrable (s:ℝ)(f:C(ℝ,ℝ)):Integrable (fun x:ℝ=>f x*phaseShape s x):=by
  apply Continuous.integrable_of_hasCompactSupport
  · unfold phaseShape;exact f.continuous.mul ((by fun_prop : Continuous (fun x:ℝ=>(1+s*((1/2-x)/hopping 0))^2/2)).mul profile_continuous)
  · apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=(0:ℝ)) (b:=1));intro x hx
    by_contra h;have hn:x∉Ioo (0:ℝ) 1:=fun hm=>h ⟨hm.1.le,hm.2.le⟩
    exact hx (by simp [phaseShape,profile,hn])

theorem finite_detector_contrast {δ:ℝ}(hδ:0≤δ)(h₂:δ≤2*hopping 0)(f:C(ℝ,ℝ))
    (hf:∀x,0≤f x)(hw:∀x,δ < |x-node| →f x=0):
    (2*hopping 0-δ)^2*readout 1 f≤δ^2*readout (-1) f:=by
  rw [first_response,first_response,←integral_const_mul,←integral_const_mul]
  apply integral_mono ((response_integrable 1 f).const_mul _) ((response_integrable (-1) f).const_mul _)
  intro x
  by_cases h:|x-node|≤δ
  · calc _=f x*((2*hopping 0-δ)^2*phaseShape 1 x):=by ring
         _≤f x*(δ^2*phaseShape (-1) x):=mul_le_mul_of_nonneg_left (contrast_point hδ h₂ h) (hf x)
         _=_:=by ring
  · simp [hw x (lt_of_not_ge h)]

end
end LQG.Phenomenology.DensityVolume
#print axioms LQG.Phenomenology.DensityVolume.first_response
#print axioms LQG.Phenomenology.DensityVolume.finite_detector_contrast

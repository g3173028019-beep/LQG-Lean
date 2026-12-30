import Mathlib.Analysis.SpecialFunctions.Arcosh
namespace LQG.Continuum.EPRLNativeSelectedRatio
noncomputable section
set_option maxHeartbeats 150000
def ratioSign (q0:ℝ):ℝ := if 1<q0 then 1 else -1
def selectRatio (q0 c:ℝ):ℝ := Real.exp (ratioSign q0*Real.arcosh c)

lemma selectRatio_log (q0 c:ℝ) : Real.log (selectRatio q0 c)=ratioSign q0*Real.arcosh c := by simp [selectRatio]
lemma selectRatio_pos (q0 c:ℝ) : 0<selectRatio q0 c := Real.exp_pos _
lemma selectRatio_ne_one (q0 c:ℝ) (hc:1<c) : selectRatio q0 c≠1 := by
  intro hh
  unfold selectRatio at hh
  have he := congrArg Real.log hh
  rw [Real.log_exp,Real.log_one] at he
  have hpos := Real.arcosh_pos hc
  unfold ratioSign at he
  split at he <;> linarith

theorem selected_ratio_trace (q0 c:ℝ) (hc:1<c) :
    selectRatio q0 c+(selectRatio q0 c)⁻¹=2*c := by
  have h : Real.cosh (ratioSign q0*Real.arcosh c)=c := by
    unfold ratioSign
    split
    · simp [Real.cosh_arcosh hc.le]
    · simp [Real.cosh_neg,Real.cosh_arcosh hc.le]
  rw [Real.cosh_eq] at h
  unfold selectRatio
  rw [←Real.exp_neg]
  linarith

theorem selected_ratio_base (q0 c:ℝ) (hq:0<q0) (hc:c=Real.cosh (Real.log q0)) :
    selectRatio q0 c=q0 := by
  unfold selectRatio ratioSign
  by_cases h:1<q0
  · rw [if_pos h,one_mul,hc,Real.arcosh_cosh (Real.log_nonneg h.le),Real.exp_log hq]
  · have hlog : Real.log q0≤0 := Real.log_nonpos hq.le (le_of_not_gt h)
    rw [if_neg h,neg_one_mul,hc,←Real.cosh_neg (Real.log q0),
      Real.arcosh_cosh (by linarith : 0≤ -Real.log q0),neg_neg,Real.exp_log hq]


theorem selectRatio_C2 {c : ℝ→ℝ} (hc : ContDiffAt ℝ 2 c 0)
    (h0 : 1<c 0) (q0:ℝ) :
    ContDiffAt ℝ 2 (fun t=>selectRatio q0 (c t)) 0 := by
  have hA : ContDiffAt ℝ 2 Real.arcosh (c 0) := Real.contDiffAt_arcosh h0
  have ht : ContDiffAt ℝ 2 (fun t : ℝ => Real.arcosh (c t)) 0 := hA.comp 0 hc
  have hconstant : ContDiffAt ℝ 2 (fun _ : ℝ => ratioSign q0) 0 := contDiffAt_const
  exact (hconstant.mul ht).exp

#print axioms selectRatio_C2
#print axioms selected_ratio_trace
#print axioms selected_ratio_base
end
end LQG.Continuum.EPRLNativeSelectedRatio

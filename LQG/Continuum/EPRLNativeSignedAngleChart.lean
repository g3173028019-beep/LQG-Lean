import LQG.Continuum.EPRLNativeSignedAngleChartBase

namespace LQG.Continuum.EPRLNativeSignedAngleChart
noncomputable section
set_option maxHeartbeats 180000
open LQG.SpinFoam
open LQG.SpinFoam.GroupHessian (coshBetween)
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeMetricDifferential
open LQG.Continuum.EPRLNativeCriticalFrames
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeAffineMetricChart
open LQG.Continuum.EPRLNativeSelectedRatio
open LQG.Continuum.EPRLFixedAreaComplement.MicroscopicStencil (actualRows)
open scoped Topology

theorem native_sign_from_cosine (r:Nat×Nat) (hr:r∈actualRows) (f:Flag) (hf:f∈faceFlags r.1 r.2)
    (i j:Nat):
    timeSign (nOne r.1 r.2 f)*timeSign (nTwo r.1 r.2 f)=ratioSign (selectedRatio r f) := by
  let X:=frameA r hr f hf i j
  let Y:=frameB r hr f hf i j
  let S:=timeSign (nOne r.1 r.2 f)*timeSign (nTwo r.1 r.2 f)
  let K:=signedCosine r f
  have hC0:coshBetween (X 0) (Y 0)=|K|:=base_hinge_frame_cosine r hr f hf i j
  have hN0:normalizedGram (nativeEdgeD f i j) (castPoint (nOne r.1 r.2 f))
    (castPoint (nTwo r.1 r.2 f)) 0=K:=native_signed_cosine_base r hr f hf i j
  have hEq:coshBetween (X 0) (Y 0)=S*normalizedGram (nativeEdgeD f i j)
      (castPoint (nOne r.1 r.2 f)) (castPoint (nTwo r.1 r.2 f)) 0 :=
    (movingFrame_cosine_first (castPoint (baryI f.order i)) (castPoint (baryI f.order j))
      f (nativeFlag_of_face r f hf) (firstTet r hr f hf) (secondTet r hr f hf)).1
  rw [hC0,hN0] at hEq
  have hAbs:1 < |K|:=(actual_future_cosine r hr f hf).2
  change S=_
  rw [native_selected_sign r hr f hf]
  change S=if 1<K then 1 else -1
  by_cases h:1<K
  · rw [if_pos h]
    have hk:0<K:=lt_trans (by norm_num) h
    rw [abs_of_pos hk] at hEq
    have hz:(S-1)*K=0:=by rw [sub_mul,←hEq,one_mul,sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hk.ne')
  · rw [if_neg h]
    have hk:K<0:=by
      by_contra! hh
      rw [abs_of_nonneg hh] at hAbs
      exact h hAbs
    rw [abs_of_neg hk] at hEq
    have hz:(S-(-1))*K=0:=by rw [sub_mul,←hEq,neg_one_mul,sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hk.ne)

theorem native_wedge_signed_angle_identity (r:Nat×Nat) (hr:r∈actualRows) (f:Flag) (hf:f∈faceFlags r.1 r.2)
    (i j:Nat) (t:ℝ):
    let N:=normalizedGram (nativeEdgeD f i j) (castPoint (nOne r.1 r.2 f)) (castPoint (nTwo r.1 r.2 f)) t
    let s:=ratioSign (selectedRatio r f)
    Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2)*nativeWedgeBoost r f i j t=s*Real.arcosh (s*N) := by
  dsimp only
  let H:=Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2)
  let K:=signedCosine r f
  let N:=normalizedGram (nativeEdgeD f i j) (castPoint (nOne r.1 r.2 f)) (castPoint (nTwo r.1 r.2 f)) t
  have hReg := (List.all_eq_true.mp ((List.all_eq_true.mp actual_wedge_regular) r hr)) f hf
  unfold wedgeRegular at hReg
  obtain ⟨_,_,_,_,_,hGram,_,_⟩:=of_decide_eq_true hReg
  have hGramR:0<(hingeGramI r.1 r.2:ℝ):=by exact_mod_cast hGram
  have hRoot:H≠0:=(Real.sqrt_pos.mpr (by positivity)).ne'
  have hs := (List.all_eq_true.mp ((List.all_eq_true.mp native_wedge_time_orientation) r hr)) f hf
  have hneg : (wedgeDataI r.1 r.2 f).den<0 := (of_decide_eq_true hs).1
  have hnegR : ((wedgeDataI r.1 r.2 f).den:ℝ)<0:=by exact_mod_cast hneg
  have hOrient:orientation (((wedgeDataI r.1 r.2 f).den:ℝ)/23328)=1 := by
    unfold orientation
    rw [if_neg (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hnegR.le (by norm_num)))]
  unfold nativeWedgeBoost signedNormalizedBoost
  rw [hOrient,native_signed_cosine_base r hr f hf i j,native_selected_sign r hr f hf]
  change H*(if 1<K then 1*Real.arcosh N/H else -1*Real.arcosh (-N)/H)=
    (if 1<K then 1 else -1)*Real.arcosh ((if 1<K then 1 else -1)*N)
  by_cases h:1<K
  · rw [if_pos h,if_pos h,one_mul,one_mul,one_mul]
    rw [mul_comm H,div_mul_cancel₀ _ hRoot]
  · rw [if_neg h,if_neg h,neg_one_mul,neg_one_mul,neg_one_mul]
    rw [mul_comm H,div_mul_cancel₀ _ hRoot]


/-- Applying the same signed arcosh to equal differentiable cosine jets
preserves their complete first jet; this is needed only for actual
native cosine curves below. -/
theorem same_signed_arcosh_jet {C B:ℝ→ℝ} {v s:ℝ}
    (he:C 0=B 0) (hc:1<C 0) (hC:HasDerivAt C v 0) (hB:HasDerivAt B v 0):
    ∃ u:ℝ,HasDerivAt (fun t=>s*Real.arcosh (C t)) u 0 ∧
      HasDerivAt (fun t=>s*Real.arcosh (B t)) u 0 := by
  have hb:1<B 0:=he ▸ hc
  have h1:HasDerivAt (fun t=>Real.arcosh (C t)) ((Real.sqrt (C 0^2-1))⁻¹*v) 0:=
    (Real.hasDerivAt_arcosh hc).comp 0 hC
  have h2:HasDerivAt (fun t=>Real.arcosh (B t)) ((Real.sqrt (C 0^2-1))⁻¹*v) 0:=by
    rw [he]
    exact (Real.hasDerivAt_arcosh hb).comp 0 hB
  exact ⟨_,h1.const_mul s,h2.const_mul s⟩

def nativeFrameCosine (r:Nat×Nat) (hr:r∈actualRows) (f:Flag) (hf:f∈faceFlags r.1 r.2) (i j:Nat) (t:ℝ):ℝ:=
  coshBetween (frameA r hr f hf i j t) (frameB r hr f hf i j t)
def nativeSignedMetricCosine (r:Nat×Nat) (f:Flag) (i j:Nat) (t:ℝ):ℝ:=
  timeSign (nOne r.1 r.2 f)*timeSign (nTwo r.1 r.2 f)*
    normalizedGram (nativeEdgeD f i j) (castPoint (nOne r.1 r.2 f)) (castPoint (nTwo r.1 r.2 f)) t

theorem native_cosine_jets (r:Nat×Nat) (hr:r∈actualRows) (f:Flag) (hf:f∈faceFlags r.1 r.2) (i j:Nat):
    nativeFrameCosine r hr f hf i j 0=nativeSignedMetricCosine r f i j 0 ∧
      ∃ v:ℝ,HasDerivAt (nativeFrameCosine r hr f hf i j) v 0 ∧
        HasDerivAt (nativeSignedMetricCosine r f i j) v 0 := by
  exact movingFrame_cosine_first (castPoint (baryI f.order i)) (castPoint (baryI f.order j))
    f (nativeFlag_of_face r f hf) (firstTet r hr f hf) (secondTet r hr f hf)

theorem native_signed_metric_point (r:Nat×Nat) (hr:r∈actualRows)
    (f:Flag) (hf:f∈faceFlags r.1 r.2) (i j:Nat) (t:ℝ):
    Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2)*nativeWedgeBoost r f i j t=
      ratioSign (selectedRatio r f)*Real.arcosh (nativeSignedMetricCosine r f i j t) := by
  unfold nativeSignedMetricCosine
  rw [native_sign_from_cosine r hr f hf i j]
  exact native_wedge_signed_angle_identity r hr f hf i j t

/-- Actual trace-selected original relative ratio has the same
signed-angle first jet as the physical native hinge wedge. -/
theorem selected_log_native_wedge_jet (r:Nat×Nat) (hr:r∈actualRows)
    (f:Flag) (hf:f∈faceFlags r.1 r.2) (i j:Nat):
    ∃ v:ℝ,HasDerivAt (fun t=>Real.log (ratioFromFrame (selectedRatio r f)
        (frameA r hr f hf i j t) (frameB r hr f hf i j t))) v 0 ∧
      HasDerivAt (fun t=>Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2)*nativeWedgeBoost r f i j t) v 0 := by
  obtain ⟨h0,v,hC,hB⟩:=native_cosine_jets r hr f hf i j
  have hc:1<nativeFrameCosine r hr f hf i j 0:=by
    change 1<coshBetween (frameA r hr f hf i j 0) (frameB r hr f hf i j 0)
    rw [base_hinge_frame_cosine]
    exact (actual_future_cosine r hr f hf).2
  obtain ⟨u,h1,h2⟩:=same_signed_arcosh_jet h0 hc hC hB (s:=ratioSign (selectedRatio r f))
  refine ⟨u,?_,?_⟩
  · simpa only [ratioFromFrame,selectRatio_log,nativeFrameCosine] using h1
  · have he:(fun t=>Real.sqrt ((hingeGramI r.1 r.2:ℝ)/324^2)*nativeWedgeBoost r f i j t)=
      fun t=>ratioSign (selectedRatio r f)*Real.arcosh (nativeSignedMetricCosine r f i j t):=
      funext (native_signed_metric_point r hr f hf i j)
    rw [he]
    exact h2

#print axioms native_sign_from_cosine
#print axioms native_wedge_signed_angle_identity
#print axioms selected_log_native_wedge_jet
end
end LQG.Continuum.EPRLNativeSignedAngleChart

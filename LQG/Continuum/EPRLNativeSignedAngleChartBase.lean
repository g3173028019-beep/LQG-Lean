import LQG.Continuum.EPRLNativeAffineMetricChart
import LQG.Continuum.EPRLNativeSelectedRatioScalar
import LQG.Continuum.EPRLNativeHingeDerivative

namespace LQG.Continuum.EPRLNativeSignedAngleChart
noncomputable section
set_option maxHeartbeats 250000
open LQG.SpinFoam
open LQG.SpinFoam.GroupHessian (coshBetween)
open LQG.SpinFoam.Benchmark (mink)
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeMetricDifferential
open LQG.Continuum.EPRLNativeCriticalFrames
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeAffineMetricChart
open LQG.Continuum.EPRLNativeSelectedRatio
open LQG.Continuum.EPRLFixedAreaComplement.MicroscopicStencil (actualRows)
open scoped Topology

def ratioFromFrame (q0:ℝ) (X Y:Frame):ℝ:=selectRatio q0 (coshBetween X Y)

theorem nativeFlag_of_face (r:Nat×Nat) (f:Flag) (hf:f∈faceFlags r.1 r.2):f∈nativeFlags :=
  (List.mem_filter.mp hf).1

theorem nativeExtra_lt (r:Nat×Nat) (hr:r∈actualRows) (f:Flag) (hf:f∈faceFlags r.1 r.2):
    (extraPairI r.1 r.2 f).1<5 ∧ (extraPairI r.1 r.2 f).2<5 := by
  have hReg := (List.all_eq_true.mp ((List.all_eq_true.mp actual_wedge_regular) r hr)) f hf
  unfold wedgeRegular at hReg
  have ht := (of_decide_eq_true hReg).1
  let l := otherVertices r.1 r.2 f
  have h0 : 0<l.length := by rw [ht]; norm_num
  have h1 : 1<l.length := by rw [ht]; norm_num
  have h0m : l[0]!∈l := by simpa [getElem!_pos l 0 h0] using List.getElem_mem (l:=l) h0
  have h1m : l[1]!∈l := by simpa [getElem!_pos l 1 h1] using List.getElem_mem (l:=l) h1
  have h0' : l[0]!<5 := List.mem_range.mp (List.mem_filter.mp h0m).1
  have h1' : l[1]!<5 := List.mem_range.mp (List.mem_filter.mp h1m).1
  unfold extraPairI
  dsimp only
  split <;> dsimp <;> first | exact ⟨h1',h0'⟩ | exact ⟨h0',h1'⟩

def firstTet (r:Nat×Nat) (hr:r∈actualRows) (f:Flag) (hf:f∈faceFlags r.1 r.2):Tet :=
  ⟨(extraPairI r.1 r.2 f).2,(nativeExtra_lt r hr f hf).2⟩
def secondTet (r:Nat×Nat) (hr:r∈actualRows) (f:Flag) (hf:f∈faceFlags r.1 r.2):Tet :=
  ⟨(extraPairI r.1 r.2 f).1,(nativeExtra_lt r hr f hf).1⟩

def frameA (r:Nat×Nat) (hr:r∈actualRows) (f:Flag) (hf:f∈faceFlags r.1 r.2) (i j:Nat):ℝ→Frame :=
  movingFrame (castPoint (baryI f.order i)) (castPoint (baryI f.order j)) f (nativeFlag_of_face r f hf) (firstTet r hr f hf)
def frameB (r:Nat×Nat) (hr:r∈actualRows) (f:Flag) (hf:f∈faceFlags r.1 r.2) (i j:Nat):ℝ→Frame :=
  movingFrame (castPoint (baryI f.order i)) (castPoint (baryI f.order j)) f (nativeFlag_of_face r f hf) (secondTet r hr f hf)

theorem frameA_smooth (r:Nat×Nat) (hr:r∈actualRows) (f:Flag) (hf:f∈faceFlags r.1 r.2) (i j:Nat) (a b:Fin 2):
    ContDiffAt ℝ 2 (fun t=>(frameA r hr f hf i j t).val a b) 0 :=by
  unfold frameA
  exact movingFrame_smooth _ _ _ _ _ _ _
theorem frameB_smooth (r:Nat×Nat) (hr:r∈actualRows) (f:Flag) (hf:f∈faceFlags r.1 r.2) (i j:Nat) (a b:Fin 2):
    ContDiffAt ℝ 2 (fun t=>(frameB r hr f hf i j t).val a b) 0 :=by
  unfold frameB
  exact movingFrame_smooth _ _ _ _ _ _ _

theorem native_signed_cosine_base (r:Nat×Nat) (hr:r∈actualRows) (f:Flag) (hf:f∈faceFlags r.1 r.2) (i j:Nat):
    normalizedGram (nativeEdgeD f i j) (castPoint (nOne r.1 r.2 f)) (castPoint (nTwo r.1 r.2 f)) 0=signedCosine r f := by
  let w:=wedgeDataI r.1 r.2 f
  let n:=nOne r.1 r.2 f
  let m:=nTwo r.1 r.2 f
  let E:=nativeEdgeD f i j
  obtain ⟨h1,h2,hA,hB,hK⟩:=native_wedge_data r.1 r.2 f
  change w.p1=invMetricI n at h1
  change w.p2=invMetricI m at h2
  change w.A1= -dotI w.p1 n at hA
  change w.A2= -dotI w.p2 m at hB
  change w.K= -dotI w.p2 n at hK
  have hreg := (List.all_eq_true.mp ((List.all_eq_true.mp actual_wedge_regular) r hr)) f hf
  unfold wedgeRegular at hreg
  obtain ⟨_,_,hAp,hBp,_,_,_,_⟩:=of_decide_eq_true hreg
  have hApR:0<(w.A1:ℝ):=by exact_mod_cast hAp
  have hBpR:0<(w.A2:ℝ):=by exact_mod_cast hBp
  have hsym:dotI (invMetricI n) m=dotI (invMetricI m) n:=by simp [dotI,invMetricI];ring
  have hA0:gramCurve E (castPoint n) (castPoint n) 0=(w.A1:ℝ)/256:=by
    rw [gram_zero,actual_dual_dot,←h1,hA];push_cast;ring
  have hB0:gramCurve E (castPoint m) (castPoint m) 0=(w.A2:ℝ)/256:=by
    rw [gram_zero,actual_dual_dot,←h2,hB];push_cast;ring
  have hK0:gramCurve E (castPoint n) (castPoint m) 0=(w.K:ℝ)/256:=by
    rw [gram_zero,actual_dual_dot,hsym,←h2,hK];push_cast;ring
  change normalizedGram E (castPoint n) (castPoint m) 0=signedCosine r f
  unfold normalizedGram signedCosine
  rw [hA0,hB0,hK0,show (w.A1:ℝ)/256*((w.A2:ℝ)/256)=
    (w.A1:ℝ)*(w.A2:ℝ)/(256^2) by ring,
    Real.sqrt_div (by positivity),Real.sqrt_sq (by norm_num : (0:ℝ)≤256)]
  field_simp
  dsimp [w]
  ring

theorem base_hinge_frame_cosine (r:Nat×Nat) (hr:r∈actualRows) (f:Flag) (hf:f∈faceFlags r.1 r.2) (i j:Nat):
    coshBetween (frameA r hr f hf i j 0) (frameB r hr f hf i j 0)=|signedCosine r f| := by
  unfold frameA frameB
  rw [movingFrame_zero,movingFrame_zero]
  unfold coshBetween
  rw [relative_trace_from_normals]
  have H1:boostGram (nativeFrame f (nativeFlag_of_face r f hf) (firstTet r hr f hf))=
    hermitianFour (futureUnit (nOne r.1 r.2 f)):=flagFrame_gram ..
  have H2:boostGram (nativeFrame f (nativeFlag_of_face r f hf) (secondTet r hr f hf))=
    hermitianFour (futureUnit (nTwo r.1 r.2 f)):=flagFrame_gram ..
  rw [H1,H2,normal_trace_pair,Complex.ofReal_re]
  linarith [(actual_future_cosine r hr f hf).1]

theorem native_selected_sign (r:Nat×Nat) (hr:r∈actualRows) (f:Flag) (hf:f∈faceFlags r.1 r.2):
    ratioSign (selectedRatio r f) = if 1<signedCosine r f then 1 else -1 := by
  have habs:1 < |signedCosine r f|:=(actual_future_cosine r hr f hf).2
  unfold ratioSign selectedRatio selectedAngle
  by_cases h:1<signedCosine r f
  · simp [h,Real.one_lt_exp_iff,Real.arcosh_pos h]
  · have hneg:1< -signedCosine r f:=by
      rwa [abs_of_nonpos (show signedCosine r f≤0 by by_contra! hh;rw [abs_of_pos hh] at habs;exact h habs)] at habs
    have hh:¬0< -Real.arcosh (-signedCosine r f):=by linarith [Real.arcosh_pos hneg]
    simp [h,Real.one_lt_exp_iff,hh]


#print axioms native_signed_cosine_base
#print axioms native_selected_sign
end
end LQG.Continuum.EPRLNativeSignedAngleChart

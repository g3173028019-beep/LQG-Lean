import LQG.Continuum.EPRLNativeMovingClosure
import LQG.Continuum.EPRLNativeFullChartVariation
import LQG.Continuum.EPRLNativeRapidityGram

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeCriticalFrames
open LQG.Continuum.EPRLNativeVertexHessian (actual_frame_cosh)
open LQG.Continuum.EPRLNativeAffineMetricChart
open LQG.Continuum.EPRLNativeSmoothCriticalChart
open LQG.Continuum.EPRLNativeSelectedRatio
open LQG.Continuum.EPRLNativeGramDefect (relativeRatio)
open LQG.Continuum.EPRLNativeFullRealLoss
open Complex Filter Finset
open scoped Topology BigOperators
set_option maxHeartbeats 500000

def nativeMovingRatio (p q:Vec) (f:Flag) (hf:f∈nativeFlags) (e:Face) (t:ℝ):ℝ:=
  actualSelectedRatio (pairRatio f e.val.1 e.val.2)
    (movingFrame p q f hf e.val.1 t) (movingFrame p q f hf e.val.2 t)

theorem chart_reference_selected_ratio {f:Flag} {hf:f∈nativeFlags} (S:CriticalConfiguration)
    (hframe:S.D.frame=nativeFrame f hf)
    (hclose:∀ a k,(∑ e:Face,if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.front e)
        else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0)=0)
    (hRatio:∀ e,sizeSq (transport (S.D.frame e.val.2) (S.D.z e))/sizeSq (transport (S.D.frame e.val.1) (S.D.z e))=pairRatio f e.val.1 e.val.2)
    (e:Face):
    relativeRatio (nativeFrame f hf e.val.1) (nativeFrame f hf e.val.2) ((fullChartReference S hframe hclose).z e)
      =pairRatio f e.val.1 e.val.2:=by
  obtain ⟨c,hc,hz⟩:=S.same_ray e
  change relativeRatio (nativeFrame f hf e.val.1) (nativeFrame f hf e.val.2) (S.ray e 0)=_
  unfold relativeRatio
  rw [hz,transport_scale,transport_scale,sizeSq_scale,sizeSq_scale,mul_div_mul_left _ _ (normSq_pos.mpr hc).ne',←hframe,hRatio]

theorem native_moving_chart_exists {f:Flag} {hf:f∈nativeFlags} (R:NativeReference f hf)
    (hRatio:∀ e,relativeRatio (nativeFrame f hf e.val.1) (nativeFrame f hf e.val.2) (R.z e)=pairRatio f e.val.1 e.val.2)
    (p q:Vec) (e:Face):
    ContDiffAt ℝ 2 (nativeMovingRatio p q f hf e) 0 ∧
      nativeMovingRatio p q f hf e 0=pairRatio f e.val.1 e.val.2 ∧
    Nonempty (SmoothFaceChart (movingFrame p q f hf e.val.1) (movingFrame p q f hf e.val.2)
      (nativeMovingRatio p q f hf e) (R.z e) (R.xi e) (R.eta e)):=by
  let X:=movingFrame p q f hf e.val.1
  let Y:=movingFrame p q f hf e.val.2
  have hX0:X 0=nativeFrame f hf e.val.1:=movingFrame_zero p q f hf e.val.1
  have hY0:Y 0=nativeFrame f hf e.val.2:=movingFrame_zero p q f hf e.val.2
  have hcos:1<coshBetween (X 0) (Y 0):=by
    rw [hX0,hY0,actual_frame_cosh]
    exact pair_cos_gt_one f hf e.val.1 e.val.2 e.property
  have hsat:lorentzRatio (X 0) (Y 0) (R.z e) (R.xi e) (R.eta e)=1:=by rw [hX0,hY0];exact R.saturates e
  have hgrad:∀ w,tangentGap (X 0) (Y 0) (R.z e) w=0:=by rw [hX0,hY0];exact R.angular e
  have H:=actual_smooth_critical_chart (movingFrame_smooth p q f hf e.val.1) (movingFrame_smooth p q f hf e.val.2)
    hcos (R.z e) (R.xi e) (R.eta e) (R.nonzero e) (R.unitFront e) (R.unitBack e) hsat hgrad
  dsimp only at H
  have hR:relativeRatio (X 0) (Y 0) (R.z e)=pairRatio f e.val.1 e.val.2:=by rw [hX0,hY0,hRatio]
  change ContDiffAt ℝ 2 (fun t=>actualSelectedRatio (relativeRatio (X 0) (Y 0) (R.z e)) (X t) (Y t)) 0 ∧
    Nonempty (SmoothFaceChart X Y (fun t=>actualSelectedRatio (relativeRatio (X 0) (Y 0) (R.z e)) (X t) (Y t))
      (R.z e) (R.xi e) (R.eta e)) at H
  rw [hR] at H
  obtain ⟨hsm,⟨C⟩⟩:=H
  have hC0:=C.critical.self_of_nhds
  have hRatio0: nativeMovingRatio p q f hf e 0=pairRatio f e.val.1 e.val.2:=by
    change actualSelectedRatio (pairRatio f e.val.1 e.val.2) (X 0) (Y 0)=_
    have he:=hC0.2.2.2.2.2
    rw [C.z_base] at he
    exact he.symm.trans hR
  exact ⟨hsm,hRatio0,⟨C⟩⟩

def nativeMovingSpin (p q:Vec) (f:Flag) (hf:f∈nativeFlags) (kappa:ℝ→ℝ) (e:Face) (t:ℝ):ℝ:=
  kappa t*movingWeight p q (EPRLNativeNodeClosure.node f e.val.1) t*
    movingWeight p q (EPRLNativeNodeClosure.node f e.val.2) t*(boostS (nativeMovingRatio p q f hf e t)).re

theorem nativeMovingSpin_zero (p q:Vec) (f:Flag) (hf:f∈nativeFlags) (kappa:ℝ→ℝ) (hk:kappa 0=1/46656)
    (r0:∀ e,nativeMovingRatio p q f hf e 0=pairRatio f e.val.1 e.val.2) (e:Face):
    nativeMovingSpin p q f hf kappa e 0=physicalArea f e.val.1 e.val.2:=by
  have h:=physical_area_weight f hf e.val.1 e.val.2 e.property
  have hq: (boostS (pairRatio f e.val.1 e.val.2)).re=pairSin f e.val.1 e.val.2:=by
    unfold boostS
    rw [←Complex.ofReal_inv,(ratio_components f hf e.val.1 e.val.2 e.property).2]
    norm_num [Complex.div_re,pairRatio]
    <;> ring
  rw [nativeMovingSpin,hk,movingWeight_zero,movingWeight_zero,r0,hq]
  linarith

theorem nativeMovingSpin_smooth (p q:Vec) (f:Flag) (hf:f∈nativeFlags) (kappa:ℝ→ℝ)
    (hk:ContDiffAt ℝ 2 kappa 0)
    (rs:∀ e,ContDiffAt ℝ 2 (nativeMovingRatio p q f hf e) 0)
    (r0:∀ e,nativeMovingRatio p q f hf e 0=pairRatio f e.val.1 e.val.2) (e:Face):
    ContDiffAt ℝ 2 (nativeMovingSpin p q f hf kappa e) 0:=by
  let r:=nativeMovingRatio p q f hf e
  have hn:r 0≠0:=(by rw [show r 0=pairRatio f e.val.1 e.val.2 from r0 e];exact (ratio_components f hf e.val.1 e.val.2 e.property).1.ne')
  have hi:ContDiffAt ℝ 2 (fun t=> (r t)⁻¹) 0:=(rs e).inv hn
  have he:(fun t=>(boostS (r t)).re)=(fun t=>(r t-(r t)⁻¹)/2):=by
    funext t
    unfold boostS
    rw [←Complex.ofReal_inv]
    simp
  unfold nativeMovingSpin
  have hs:ContDiffAt ℝ 2 (fun t=>(boostS (r t)).re) 0:=by
    rw [he]
    exact ((rs e).sub hi).div_const 2
  exact ((hk.mul (movingWeight_smooth p q f hf e.val.1)).mul (movingWeight_smooth p q f hf e.val.2)).mul hs

/-- The genuine moving native metric has a single actual frame per
tetrahedron, one smooth critical original ray per face, and the true
signed conormal spin scale. All reference coherent labels are fixed
to the selected original physical chart, not reselected independently. -/
theorem actual_native_moving_variation {f:Flag} {hf:f∈nativeFlags} (R:NativeReference f hf)
    (hRatio:∀ e,relativeRatio (nativeFrame f hf e.val.1) (nativeFrame f hf e.val.2) (R.z e)=pairRatio f e.val.1 e.val.2)
    (p q:Vec) (kappa:ℝ→ℝ) (hk:ContDiffAt ℝ 2 kappa 0) (hk0:kappa 0=1/46656):
    ∃ V:VertexVariation R,
      (∀ i t,V.frames i t=movingFrame p q f hf i t) ∧
      (∀ e,V.spin e=nativeMovingSpin p q f hf kappa e) ∧
      (∀ᶠ t in 𝓝 0,∀ e,V.rays e t≠(0,0) ∧ sizeSq (V.front e t)=1 ∧ sizeSq (V.back e t)=1 ∧
         lorentzRatio (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t)=1 ∧
         (∀ w,tangentGap (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t) w=0) ∧
         relativeRatio (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t)=nativeMovingRatio p q f hf e t) ∧
      (∀ a k,∀ᶠ t in 𝓝 0,(∑ e:Face,if e.val.1=a then V.spin e t*boundaryAxis k (V.front e t)
        else if e.val.2=a then V.spin e t*boundaryAxis k (V.back e t) else 0)=0):=by
  have H:=fun e=>native_moving_chart_exists R hRatio p q e
  let C (e:Face):SmoothFaceChart (movingFrame p q f hf e.val.1) (movingFrame p q f hf e.val.2)
      (nativeMovingRatio p q f hf e) (R.z e) (R.xi e) (R.eta e):=Classical.choice (H e).2.2
  let V:VertexVariation R:=
    {frames:=movingFrame p q f hf
     rays:=fun e=>(C e).z
     front:=fun e=>(C e).xi
     back:=fun e=>(C e).eta
     spin:=nativeMovingSpin p q f hf kappa
     frames0:=movingFrame_zero p q f hf
     rays0:=fun e=>(C e).z_base
     front0:=fun e=>(C e).xi_base
     back0:=fun e=>(C e).eta_base
     spin0:=nativeMovingSpin_zero p q f hf kappa hk0 (fun e=>(H e).2.1)
     frameSmooth:=movingFrame_smooth p q f hf
     raySmooth:=fun e=>(C e).z_smooth
     frontSmooth:=fun e=>(C e).xi_smooth
     backSmooth:=fun e=>(C e).eta_smooth
     spinSmooth:=nativeMovingSpin_smooth p q f hf kappa hk (fun e=>(H e).1) (fun e=>(H e).2.1)
     unitFront:=fun e=>(C e).critical.mono fun t h=>h.2.1
     unitBack:=fun e=>(C e).critical.mono fun t h=>h.2.2.1}
  refine ⟨V,fun _ _=>rfl,fun _=>rfl,?_,?_⟩
  · exact Filter.eventually_all.mpr (fun e=>(C e).critical)
  · intro a k
    exact native_moving_face_closure p q f hf R.z R.xi R.eta (nativeMovingRatio p q f hf) C kappa a k

#print axioms native_moving_chart_exists
#print axioms actual_native_moving_variation
end
end LQG.Continuum.EPRLNativeFullChart

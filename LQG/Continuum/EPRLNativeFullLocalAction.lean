import LQG.Continuum.EPRLOriginalFixedReferenceLog
import LQG.Continuum.EPRLNativeMixedGroup

namespace LQG.Continuum.EPRLNativeFullLocalAction
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLOriginalRealLoss
open LQG.Continuum.EPRLOriginalMixedProbe
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open LQG.Continuum.EPRLNativeMixedTangents
open LQG.Continuum.EPRLNativeMixedGroup
open LQG.Continuum.EPRLOriginalAngularLinearization
open LQG.Continuum.EPRLOriginalGroupLinearization
open Complex Filter
open scoped BigOperators Topology
variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf} (V:VertexVariation R)

def actualEndData (e:Face) (t:ℝ):EndData :=
  ((V.endA e t,V.endB e t),(V.front e t,V.back e t))
def refK (gamma:ℝ) (e:Face):ℂ:=actualKernel gamma (actualEndData V e 0)
def fullWedge (gamma:ℝ) (e:Face) (t:ℝ):ℂ:=
  fixedReferenceLog gamma (V.spin e t) (refK V gamma e) (actualEndData V e t)
def fullVertex (gamma:ℝ) (t:ℝ):ℂ:=∑ e:Face,fullWedge V gamma e t

theorem refK_unit (gamma:ℝ) (e:Face):‖refK V gamma e‖=1:=by
  have hm:=coherentKernel_normSq 1 (gamma/2) (V.endA e 0) (V.endB e 0) (V.front e 0) (V.back e 0)
  rw [show wedgeRatio (V.endA e 0) (V.endB e 0) (V.front e 0) (V.back e 0)=1 from V.ref_saturated e,
    one_pow,normSq_eq_norm_sq] at hm
  change ‖refK V gamma e‖^2=1 at hm
  nlinarith [norm_nonneg (refK V gamma e)]

theorem refK_ne (gamma:ℝ) (e:Face):refK V gamma e≠0:=native_probe_nonzero V gamma e

theorem full_vertex_real_exact (gamma:ℝ) (t:ℝ):(fullVertex V gamma t).re=V.vertexReal gamma t := by
  unfold fullVertex VertexVariation.vertexReal
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact fixedReferenceLog_real gamma _ _ _ (refK_unit V gamma e)

theorem actual_end_smooth (e:Face):ContDiffAt ℝ 2 (actualEndData V e) 0 :=
  ((transported_smooth (V.frameSmooth e.val.1) (V.raySmooth e)).prodMk
    (transported_smooth (V.frameSmooth e.val.2) (V.raySmooth e))).prodMk
    ((V.frontSmooth e).prodMk (V.backSmooth e))

theorem original_fixed_chart (gamma:ℝ) (e:Face):
    ∀ᶠ t in 𝓝 0,actualKernel gamma (actualEndData V e t)≠0 ∧
      actualKernel gamma (actualEndData V e t)/refK V gamma e∈slitPlane := by
  have H:ContinuousAt (fun t=>actualKernel gamma (actualEndData V e t)) 0:=
    (actualKernel_smooth gamma _ (V.wedge_data e).1 (V.wedge_data e).2.1).continuousAt.comp (actual_end_smooth V e).continuousAt
  have hQ:ContinuousAt (fun t=>actualKernel gamma (actualEndData V e t)/refK V gamma e) 0:=H.div_const _
  have h0:(fun t=>actualKernel gamma (actualEndData V e t)/refK V gamma e) 0∈slitPlane:=by
    change refK V gamma e/refK V gamma e∈slitPlane
    rw [div_self (refK_ne V gamma e)]
    exact one_mem_slitPlane
  filter_upwards [H.eventually_ne (refK_ne V gamma e), hQ.eventually_mem (isOpen_slitPlane.mem_nhds h0)] with t hK hS
  exact ⟨hK,hS⟩

def angularData (e:Face) (w:Spinor) (t s:ℝ):EndData :=
  ((transport (V.frames e.val.1 t) (spinLine (V.rays e t) w s),
    transport (V.frames e.val.2 t) (spinLine (V.rays e t) w s)),(V.front e t,V.back e t))
def angularWedge (gamma:ℝ) (e:Face) (w:Spinor) (t s:ℝ):ℂ :=
  fixedReferenceLog gamma (V.spin e t) (refK V gamma e) (angularData V e w t s)

theorem spinLine_first (a b:Spinor):HasDerivAt (spinLine a b) b 0 := by
  have hc:(HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 0):=(hasDerivAt_id (0:ℝ)).ofReal_comp
  have h1:HasDerivAt (fun s:ℝ=>a.1+(s:ℂ)*b.1) b.1 0 := by simpa using (hc.mul_const b.1).const_add a.1
  have h2:HasDerivAt (fun s:ℝ=>a.2+(s:ℂ)*b.2) b.2 0 := by simpa using (hc.mul_const b.2).const_add a.2
  exact h1.prodMk h2

theorem literal_native_angular_mixed (gamma:ℝ) (e:Face) (w:Spinor):
    deriv (fun t=>(deriv (angularWedge V gamma e w t) 0).im) 0=
      deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
        (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0 := by
  have hEq:(fun t=>(deriv (angularWedge V gamma e w t) 0).im)=ᶠ[𝓝 0]
     (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
        (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) := by
    filter_upwards [original_fixed_chart V gamma e,(V.raySmooth e).continuousAt.eventually_ne (V.ray_nonzero e)] with t H hz
    let D:=actualEndData V e t
    let W:EndData:=((transport (V.frames e.val.1 t) w,transport (V.frames e.val.2 t) w),(0,0))
    have h0:angularData V e w t 0=D:=by simp [angularData,D,actualEndData,VertexVariation.endA,VertexVariation.endB]
    have hW:HasDerivAt (angularData V e w t) W 0:=by
      unfold angularData W
      simp_rw [transport_spinLine]
      exact ((spinLine_first _ _).prodMk (spinLine_first _ _)).prodMk (hasDerivAt_const _ _)
    have H1:=fixed_reference_probe_formula gamma (V.spin e t) (refK V gamma e) D W h0 hW
      (transport_ne_zero _ hz) (transport_ne_zero _ hz) H.1 (refK_ne V gamma e) H.2
    have H2:=angular_probe_formula gamma (V.spin e t) (V.frames e.val.1 t) (V.frames e.val.2 t)
      (V.rays e t) (V.front e t) (V.back e t) w hz H.1
    exact H1.trans H2.symm
  exact hEq.deriv_eq

def nodeData (a:Tet) (k:Fin 3) (e:Face) (t s:ℝ):EndData :=
  ((movingEnd (V.frames e.val.1 t) (nativeNodeGen V a k e.val.1 t) (fun _=>V.rays e t) s,
    movingEnd (V.frames e.val.2 t) (nativeNodeGen V a k e.val.2 t) (fun _=>V.rays e t) s),
    (V.front e t,V.back e t))
def nodeWedge (gamma:ℝ) (a:Tet) (k:Fin 3) (e:Face) (t s:ℝ):ℂ :=
  fixedReferenceLog gamma (V.spin e t) (refK V gamma e) (nodeData V a k e t s)
def nodeVertex (gamma:ℝ) (a:Tet) (k:Fin 3) (t s:ℝ):ℂ :=
  ∑ e:Face,nodeWedge V gamma a k e t s

/-- All faces of the actual common-node probe vary together in the
same original fixed-reference full action. Its actual mixed derivative
is exactly the sum of the original group probes already used in the
native rigidity theorem. -/
theorem literal_native_group_mixed (gamma:ℝ) (a:Tet) (k:Fin 3):
    deriv (fun t=>(deriv (nodeVertex V gamma a k t) 0).im) 0=
      deriv (fun t=>nodeProbeValue gamma (nativeFrameCurve V t)
        (fun e=>V.spin e t) (fun e=>V.rays e t) (fun e=>V.front e t) (fun e=>V.back e t) a k) 0 := by
  have hall:∀ᶠ t in 𝓝 0,∀ e:Face,actualKernel gamma (actualEndData V e t)≠0 ∧
      actualKernel gamma (actualEndData V e t)/refK V gamma e∈slitPlane ∧ V.rays e t≠(0,0) :=
    Filter.eventually_all.mpr (fun e=>by
      filter_upwards [original_fixed_chart V gamma e,(V.raySmooth e).continuousAt.eventually_ne (V.ray_nonzero e)] with t H hz
      exact ⟨H.1,H.2,hz⟩)
  have hEq:(fun t=>(deriv (nodeVertex V gamma a k t) 0).im)=ᶠ[𝓝 0]
      (fun t=>nodeProbeValue gamma (nativeFrameCurve V t)
        (fun e=>V.spin e t) (fun e=>V.rays e t) (fun e=>V.front e t) (fun e=>V.back e t) a k) := by
    filter_upwards [hall] with t H
    let D e:=actualEndData V e t
    let W(e:Face):EndData:=((endVelocity (V.frames e.val.1 t) (nativeNodeGen V a k e.val.1 t) (V.rays e t) 0,
      endVelocity (V.frames e.val.2 t) (nativeNodeGen V a k e.val.2 t) (V.rays e t) 0),(0,0))
    have hd (e:Face):HasDerivAt (nodeWedge V gamma a k e t)
        ((2*V.spin e t) • (fderiv ℝ (actualKernel gamma) (D e) (W e)/actualKernel gamma (D e))) 0 := by
      have h0:nodeData V a k e t 0=D e:=by simp [nodeData,D,actualEndData,VertexVariation.endA,VertexVariation.endB,moving_zero]
      have hW:HasDerivAt (nodeData V a k e t) (W e) 0:=
        ((moving_slope _ _ (native_node_trace V a k _ t) (hasDerivAt_const 0 _)).prodMk
          (moving_slope _ _ (native_node_trace V a k _ t) (hasDerivAt_const 0 _))).prodMk (hasDerivAt_const _ _)
      exact fixed_reference_probe_derivative _ _ _ _ _ h0 hW
        (transport_ne_zero _ (H e).2.2) (transport_ne_zero _ (H e).2.2) (H e).1 (refK_ne V gamma e) (H e).2.1
    have hdSum:=HasDerivAt.fun_sum (u:=Finset.univ) (fun e _=>hd e)
    have hD:deriv (nodeVertex V gamma a k t) 0=∑ e:Face,((2*V.spin e t) •
      (fderiv ℝ (actualKernel gamma) (D e) (W e)/actualKernel gamma (D e))):=hdSum.deriv
    rw [hD,Complex.im_sum]
    unfold nodeProbeValue
    apply Finset.sum_congr rfl
    intro e _
    exact (group_probe_formula gamma (V.spin e t) (V.frames e.val.1 t) (V.frames e.val.2 t)
      _ _ (native_node_trace V a k _ t) (native_node_trace V a k _ t) _ _ _ (H e).2.2 (H e).1).symm
  exact hEq.deriv_eq

#print axioms full_vertex_real_exact
#print axioms literal_native_angular_mixed
#print axioms literal_native_group_mixed
end
end LQG.Continuum.EPRLNativeFullLocalAction

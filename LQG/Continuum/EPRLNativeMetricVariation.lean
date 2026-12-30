import LQG.Continuum.EPRLNativeMovingVariation
import LQG.Continuum.EPRLNativeMetricBasisMotion

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeAffineMetricChart
open LQG.Continuum.EPRLNativeConormalRigidity (geometricScale geometricScale_zero nativeEdgeMatrix edgeVelocityMatrix)
open LQG.Continuum.EPRLNativeGramDefect (relativeRatio)
open LQG.Continuum.EPRLNativeFullRealLoss
open Complex Filter Finset Matrix
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 400000

theorem geometricScale_C2 (f:Flag) (k:ℝ) (dX:Fin 5→Vec):ContDiffAt ℝ 2 (geometricScale f k dX) 0:=by
  have hD:ContDiff ℝ 2 (fun t:ℝ=>(nativeEdgeMatrix f+t•edgeVelocityMatrix dX).det):=by
    simp only [Matrix.det_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    fun_prop
  exact (contDiff_const.mul (hD.div_const _)).contDiffAt

def metricKappa (p q:Vec) (f:Flag):ℝ→ℝ:=geometricScale f (1/46656) (metricMotion p q f)
theorem actual_native_metric_variation {f:Flag} {hf:f∈nativeFlags} (R:NativeReference f hf)
    (hRatio:∀ e,relativeRatio (nativeFrame f hf e.val.1) (nativeFrame f hf e.val.2) (R.z e)=pairRatio f e.val.1 e.val.2)
    (p q:Vec):
    ∃ V:VertexVariation R,
      (∀ i t,V.frames i t=movingFrame p q f hf i t) ∧
      (∀ e,V.spin e=nativeMovingSpin p q f hf (metricKappa p q f) e) ∧
      (∀ᶠ t in 𝓝 0,∀ e,V.rays e t≠(0,0) ∧ sizeSq (V.front e t)=1 ∧ sizeSq (V.back e t)=1 ∧
         lorentzRatio (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t)=1 ∧
         (∀ w,tangentGap (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t) w=0) ∧
         relativeRatio (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t)=nativeMovingRatio p q f hf e t) ∧
      (∀ a k,∀ᶠ t in 𝓝 0,(∑ e:Face,if e.val.1=a then V.spin e t*boundaryAxis k (V.front e t)
        else if e.val.2=a then V.spin e t*boundaryAxis k (V.back e t) else 0)=0):=by
  exact actual_native_moving_variation R hRatio p q (metricKappa p q f)
    (geometricScale_C2 _ _ _) (geometricScale_zero f hf _ _)

#print axioms actual_native_metric_variation
end
end LQG.Continuum.EPRLNativeFullChart


import LQG.Continuum.EPRLNativeMetricVariation
import LQG.Continuum.EPRLNativeForwardMetricGram
import LQG.Continuum.EPRLNativeExplicitBoundaryMetric

namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open LQG.SpinFoam
open EPRLNativeConormalRigidity EPRLNativeWedgeDerivative EPRLNativeFullRealLoss
open EPRLNativeNodeClosure EPRLNativeFullChart EPRLNativeAffineMetricChart
open EPRLNativeFluxGramReadout EPRLNativeIntrinsicRodReadout EPRLNativeFixedAreaInverse
open EPRLNativeSchurLossAlgebra EPRLTetraShapeReconstruction EPRLBulkGeometricPencil
open EPRLNativeGramDefect (relativeRatio)
open Filter Matrix
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 500000

def boundaryMotion {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf}
    (V:VertexVariation R):BoundaryDomain :=
  fun b=>match b with
  | .inl i=>deriv (V.spin (triangleFace i)) 0
  | .inr (a,k)=>deriv (coherentShape V a (tetOpp a (shapePair k).1) (tetOpp a (shapePair k).2)) 0

theorem boundary_motion_spin {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf}
    (V:VertexVariation R) (e:Face):
    deriv (V.spin e) 0=boundaryMotion V (.inl (faceSlot e)):=by
  unfold boundaryMotion
  change deriv (V.spin e) 0=deriv (V.spin (triangleFace (faceSlot e))) 0
  have he:triangleFace (faceSlot e)=e:=(Equiv.ofBijective triangleFace triangleFace_bijective).apply_symm_apply e
  rw [he]

/-- Forward local metric basis: an actual original moving spin-frame
and coherent critical variation exists for each independent physical
squared rod, and the original boundary spin and shape first jets are
literally the concrete native local metric coordinate. -/
theorem actual_native_forward_basis (f:Fin 24) (i:Fin 10)
    (R:NativeReference (nativeFlagOf f) (native_flagOf_mem f))
    (hRatio:∀ e,relativeRatio (nativeFrame (nativeFlagOf f) (native_flagOf_mem f) e.val.1)
      (nativeFrame (nativeFlagOf f) (native_flagOf_mem f) e.val.2) (R.z e)=
      pairRatio (nativeFlagOf f) e.val.1 e.val.2):
    let F:=nativeFlagOf f
    let p:=covector F (Fin.ofNat 5 (ed[i.val]!).1)
    let q:=covector F (Fin.ofNat 5 (ed[i.val]!).2)
    ∃ V:VertexVariation R,
      realVec (boundaryMotion V)=nativeLocalMetric concreteNativeShape f (realVec (fun k=>if k=i then 1 else 0)) ∧
      (∀ a t,V.frames a t=movingFrame p q F (native_flagOf_mem f) a t) ∧
      (∀ᶠ t in 𝓝 0,∀ e,V.rays e t≠(0,0) ∧ sizeSq (V.front e t)=1 ∧ sizeSq (V.back e t)=1 ∧
        lorentzRatio (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t)=1 ∧
        (∀ w,tangentGap (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t) w=0) ∧
        relativeRatio (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t)=nativeMovingRatio p q F (native_flagOf_mem f) e t) ∧
      (∀ a k,∀ᶠ t in 𝓝 0,(∑ e:Face,if e.val.1=a then V.spin e t*boundaryAxis k (V.front e t)
        else if e.val.2=a then V.spin e t*boundaryAxis k (V.back e t) else 0)=0) := by
  dsimp only
  let F:=nativeFlagOf f
  let p:=covector F (Fin.ofNat 5 (ed[i.val]!).1)
  let q:=covector F (Fin.ofNat 5 (ed[i.val]!).2)
  obtain ⟨V,hX,hj,hCrit,hCl⟩:=actual_native_metric_variation R hRatio p q
  have hX' (a:Tet):V.frames a=movingFrame p q F (native_flagOf_mem f) a:=funext (hX a)
  have hCrit' (e:Face):∀ᶠ t in 𝓝 0,V.rays e t≠(0,0) ∧ sizeSq (V.front e t)=1 ∧ sizeSq (V.back e t)=1 ∧
      lorentzRatio (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t)=1 ∧
      (∀ w,tangentGap (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t) w=0) ∧
      relativeRatio (V.frames e.val.1 t) (V.frames e.val.2 t) (V.rays e t)=nativeMovingRatio p q F (native_flagOf_mem f) e t :=
    hCrit.mono (fun t ht=>ht e)
  obtain ⟨hG,hA⟩:=actual_forward_metric_readouts V p q (metricMotion p q F)
    (nativeMovingRatio p q F (native_flagOf_mem f)) hX' hCrit' (fun e t=>congrFun (hj e) t)
  have hR:=actual_native_real_boundary_metric_explicit f V (boundaryMotion V)
    (boundary_motion_spin V) (fun a k=>rfl) _ (metricMotion p q F) (metricNormal p q F)
    (metric_inverse_motion p q F) hA hG
  have hBasis:nativeRodVelocity f (metricMotion p q F)=fun k=>if k=i then 1 else 0:=funext (native_metric_basis_rod f i)
  rw [hBasis] at hR
  exact ⟨V,hR,hX,hCrit,hCl⟩

#print axioms boundary_motion_spin
#print axioms actual_native_forward_basis
end
end LQG.Continuum.EPRLNativeSewnIncidence

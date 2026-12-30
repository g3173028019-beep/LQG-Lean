import LQG.Continuum.EPRLNativeOrientedNodeClosure
import LQG.Continuum.EPRLNativeFullChartStationary
import LQG.Continuum.EPRLNativeFullChartBoundaryJet
import LQG.Continuum.EPRLNativeFullChartCP1Bridge
import LQG.Continuum.EPRLNativeActualLocalMetricKernel
import LQG.Continuum.EPRLNativeFiveGramRegularity

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeConcreteBoundaryChart
open LQG.Continuum.EPRLNativeFiveGramChart
open LQG.Continuum.EPRLNativeSewnIncidence
open LQG.Continuum.EPRLNativeSchurLossAlgebra
open LQG.Continuum.EPRLNativeFullLocalAction
open LQG.Continuum.EPRLNativeMixedGroup
open LQG.Continuum.EPRLOriginalGroupLinearization
open LQG.Continuum.EPRLOriginalAngularLinearization
open Filter Complex Finset
open scoped Topology BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 8000

theorem actual_native_oriented_chart_exists (f:Fin 24):
    ∃ S:CriticalConfiguration, S.D.frame=nativeFrame (nativeFlagOf f) (native_flagOf_mem f) ∧
      (∀ e,S.D.twoSpin e=1) ∧
      (∀ e,sizeSq (transport (S.D.frame e.val.2) (S.D.z e))/sizeSq (transport (S.D.frame e.val.1) (S.D.z e))=pairRatio (nativeFlagOf f) e.val.1 e.val.2) ∧
      (∀ a k,(∑ e:Face,if e.val.1=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis k (S.D.front e)
        else if e.val.2=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0)=0) ∧
      ∃ B:NativeBoundaryChart S,∀ a,∀ᶠ x in 𝓝 (0:TetraDomain),
        (∀ i,sizeSq (chartTetraSpin B a i x)=1) ∧
        fiveGram (chartTetraNormal B a x)=fiveGram (nativeTetraNormal S a)+x := by
  obtain ⟨z,xi,eta,hface,hclose⟩:=actual_native_oriented_node_closure (nativeFlagOf f) (native_flagOf_mem f)
  let D:VertexDatum:=⟨nativeFrame (nativeFlagOf f) (native_flagOf_mem f),z,fun e=>(hface e).1,
    xi,eta,fun e=>(hface e).2.1,fun e=>(hface e).2.2.1,fun _=>1⟩
  let S:CriticalConfiguration:=⟨D,fun e=>(hface e).2.2.2.1,fun e=>(hface e).2.2.2.2.2,fun _=>by change 0<(1:ℕ);decide⟩
  have Hr:nativeTetraRegular S:=fun a=>actual_critical_normals_nondegenerate (hf:=native_flagOf_mem f) S rfl hclose a
  exact ⟨S,rfl,fun _=>rfl,fun e=>(hface e).2.2.2.2.1,hclose,concrete_native_boundary_chart S Hr⟩

#print axioms actual_native_oriented_chart_exists
end
end LQG.Continuum.EPRLNativeFullChart

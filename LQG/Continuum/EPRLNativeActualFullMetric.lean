import LQG.Continuum.EPRLNativeFullChartLossLine
import LQG.Continuum.EPRLNativeFullChartStationary
import LQG.Continuum.EPRLNativeFullChartBoundaryJet
import LQG.Continuum.EPRLNativeFullChartCP1Bridge
import LQG.Continuum.EPRLNativeCP1Mixed
import LQG.Continuum.EPRLNativeActualLocalMetricKernel
import LQG.Continuum.EPRLNativeFullGroupMixed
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

theorem actual_full_real_metric (f:Fin 24) (S:CriticalConfiguration)
    (hframe:S.D.frame=nativeFrame (nativeFlagOf f) (native_flagOf_mem f))
    (hclose:∀ a k,(∑ e:Face,if e.val.1=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis k (S.D.front e)
      else if e.val.2=a then physicalArea (nativeFlagOf f) e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0)=0)
    (B:NativeBoundaryChart S) (gamma:ℝ) (one:∀ e,S.D.twoSpin e=1)
    (hB:∀ a,∀ᶠ x in 𝓝 (0:TetraDomain),(∀ i,sizeSq (chartTetraSpin B a i x)=1) ∧
      fiveGram (chartTetraNormal B a x)=fiveGram (nativeTetraNormal S a)+x)
    (v:FullLocalDomain) (loss:(fullH S B (nativeFlagOf f) gamma v v).re=0)
    (mixed:∀ p:LieDomain,fullH S B (nativeFlagOf f) gamma v (0,p)=0):
    ∃ p:Fin 10→ℝ,realVec v.1=nativeLocalMetric concreteNativeShape f (realVec p):=by
  let W:=fullChartVariation (hf:=native_flagOf_mem f) S hframe hclose B v
  have hg:=actual_full_internal_gradient S B (nativeFlagOf f) gamma one hclose
  have hl:iteratedDeriv 2 (W.vertexReal gamma) 0=0:=(actual_full_loss_line (hf:=native_flagOf_mem f) S hframe hclose B gamma one v).symm.trans loss
  apply actual_native_local_metric_kernel f W v.1 gamma 0
  · intro e;exact (actual_chart_spin_jet (hf:=native_flagOf_mem f) S hframe hclose B v e).deriv
  · intro a k;exact (actual_chart_shape_jet (hf:=native_flagOf_mem f) S hframe hclose B v hB a k).deriv
  · exact hl
  · intro e w
    rw [←literal_native_angular_mixed W gamma e w]
    have H:=actual_cp1_mixed_zero S B (nativeFlagOf f) gamma one v e w hg mixed
    have Eq:(fun t s:ℝ=>actualCP1Wedge S B (nativeFlagOf f) gamma e (t • v) w s)=
        (fun t s:ℝ=>angularWedge W gamma e w t s):=by
      funext t s
      exact fullChartVariation_cp1_wedge (hf:=native_flagOf_mem f) S hframe hclose B v gamma e w t s
    have H' := congrArg (fun K:ℝ→ℝ→ℂ=>deriv (fun t=>(deriv (K t) 0).im) 0) Eq
    exact H'.symm.trans H
  · intro a
    refine Fin.cases ?_ (fun i=>?_) a
    · intro h;exact (h rfl).elim
    · intro _ k
      exact actual_full_group_mixed_zero (hf:=native_flagOf_mem f) S hframe hclose B v gamma one hg mixed i k

#print axioms actual_full_real_metric
end
end LQG.Continuum.EPRLNativeFullChart

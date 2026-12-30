import LQG.Continuum.EPRLNativeFullChartVariation
import LQG.Continuum.EPRLNativeConcreteBoundaryChart
import LQG.Continuum.EPRLTetraFiveShapeReadout

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeFluxGramReadout
open LQG.Continuum.EPRLNativeConcreteBoundaryChart
open LQG.Continuum.EPRLNativeFiveGramChart
open LQG.Continuum.EPRLTetraShapeReconstruction (shapePair)
open Filter Matrix
open scoped Topology BigOperators Matrix
set_option maxHeartbeats 250000

variable {f:Flag} {hf:f∈nativeFlags} (S:CriticalConfiguration)
  (hframe:S.D.frame=nativeFrame f hf)
  (hclose:∀ a k,(∑ e:Face,if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.front e)
      else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0)=0)

theorem actual_chart_spin_jet (B:NativeBoundaryChart S) (v:FullLocalDomain) (e:Face):
    HasDerivAt ((fullChartVariation S hframe hclose B v).spin e) (v.1 (.inl (faceSlot e))) 0 := by
  change HasDerivAt (fun t:ℝ=>physicalArea f e.val.1 e.val.2+t*v.1 (.inl (faceSlot e))) _ 0
  simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (v.1 (.inl (faceSlot e)))).const_add
    (physicalArea f e.val.1 e.val.2)

theorem actual_chart_tet_spin (B:NativeBoundaryChart S) (v:FullLocalDomain) (a:Tet) (i:Fin 4):
    faceSpin (fullChartVariation S hframe hclose B v) a (tetOpp a i)=
      (fullChartVariation S hframe hclose B v).spin (tetFace a i) := by
  funext t
  by_cases h:a<tetOpp a i
  · simp [faceSpin,tetFace,h]
  · have h':tetOpp a i<a:=(lt_or_gt_of_ne (tetOpp_ne a i)).resolve_left h
    simp [faceSpin,tetFace,h,h']

theorem actual_chart_normal_component (B:NativeBoundaryChart S) (v:FullLocalDomain)
    (a:Tet) (i:Fin 4) (k:Fin 3) (t:ℝ):
    coherentAxis (fullChartVariation S hframe hclose B v) a (tetOpp a i) k t=
      chartTetraNormal B a (chartLineTetra v a t) i k := by
  by_cases h:a<tetOpp a i
  · simp [coherentAxis,chartTetraNormal,chartTetraSpin,tetFace,h,fullChartVariation]
  · have h':tetOpp a i<a:=(lt_or_gt_of_ne (tetOpp_ne a i)).resolve_left h
    simp [coherentAxis,chartTetraNormal,chartTetraSpin,tetFace,h,h',h'.ne,fullChartVariation]

theorem actual_chart_tet_shape (B:NativeBoundaryChart S) (v:FullLocalDomain)
    (a:Tet) (k:Fin 5) (t:ℝ):
    coherentShape (fullChartVariation S hframe hclose B v) a
      (tetOpp a (shapePair k).1) (tetOpp a (shapePair k).2) t=
      fiveGram (chartTetraNormal B a (chartLineTetra v a t)) k := by
  change (∑ j:Fin 3,coherentAxis (fullChartVariation S hframe hclose B v) a (tetOpp a (shapePair k).1) j t*
    coherentAxis (fullChartVariation S hframe hclose B v) a (tetOpp a (shapePair k).2) j t)=_
  simp_rw [actual_chart_normal_component S hframe hclose B v]
  rfl

/-- Literal physical full-chart shape increment is the first derivative
of the original coherent normal Gram shape. The local S coordinate
is exactly the input boundary coordinate, not an assumed chart. -/
theorem actual_chart_shape_jet (B:NativeBoundaryChart S) (v:FullLocalDomain)
    (hB:∀ a,∀ᶠ x in 𝓝 (0:TetraDomain),
      (∀ i,sizeSq (chartTetraSpin B a i x)=1) ∧
      fiveGram (chartTetraNormal B a x)=fiveGram (nativeTetraNormal S a)+x)
    (a:Tet) (k:Fin 5):
    HasDerivAt (coherentShape (fullChartVariation S hframe hclose B v) a
      (tetOpp a (shapePair k).1) (tetOpp a (shapePair k).2)) (v.1 (.inr (a,k))) 0 := by
  have hT:Tendsto (chartLineTetra v a) (𝓝 0) (𝓝 (chartLineTetra v a 0)):=
    (chartLineTetra_smooth v a).continuous.continuousAt.tendsto
  rw [chartLineTetra_zero] at hT
  have he:coherentShape (fullChartVariation S hframe hclose B v) a
      (tetOpp a (shapePair k).1) (tetOpp a (shapePair k).2)=ᶠ[𝓝 0]
        (fun t:ℝ=>fiveGram (nativeTetraNormal S a) k+t*v.1 (.inr (a,k))) := by
    filter_upwards [hT.eventually (hB a)] with t ht
    change coherentShape (fullChartVariation S hframe hclose B v) a
      (tetOpp a (shapePair k).1) (tetOpp a (shapePair k).2) t=_
    rw [actual_chart_tet_shape]
    exact congrFun ht.2 k
  simpa only [one_mul] using (((hasDerivAt_id' (0:ℝ)).mul_const (v.1 (.inr (a,k)))).const_add
    (fiveGram (nativeTetraNormal S a) k)).congr_of_eventuallyEq he

#print axioms actual_chart_spin_jet
#print axioms actual_chart_tet_spin
#print axioms actual_chart_shape_jet
end
end LQG.Continuum.EPRLNativeFullChart

import LQG.Continuum.EPRLNativeActualBoundaryMetric

/-! Literal real boundary tangent in the full original coherent chart
is the concrete native geometric area/five-Gram readout of the same
ten actual squared-rod derivatives. No arbitrary local metric-map
identification assumption is left after physical bivector matching. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open EPRLNativeFixedAreaInverse EPRLNativeIntrinsicRodReadout EPRLNativeFluxGramReadout
open EPRLNativeConormalRigidity EPRLNativeWedgeDerivative EPRLNativeFullRealLoss
open EPRLNativeFullChart EPRLNativeSchurLossAlgebra EPRLTetraShapeReconstruction
open LQG.SpinFoam Matrix
open scoped BigOperators Matrix
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

private theorem actual_area_face_rep_explicit : ∀ f:Fin 24,∀ i:Fin 10,
    ∃ a:Fin 5,∃ j:Fin 4,localFaceIx f a j=i ∧ a<tetOpp a j ∧ tetFace a j=triangleFace i := by decide +kernel

private lemma actual_faceSlot_triangle_explicit (i:Fin 10):faceSlot (triangleFace i)=i := by
  exact (Equiv.ofBijective triangleFace triangleFace_bijective).symm_apply_apply i

/-- The original coherent boundary area and five physical shape jets
of a geometric first-jet reconstruction are the actual real local
metric chart on one true ten-component rod direction. -/
theorem actual_native_real_boundary_metric_explicit (f:Fin 24)
    {N:NativeReference (nativeFlagOf f) (native_flagOf_mem f)}
    (V:VertexVariation N) (b:BoundaryDomain)
    (hSpin:∀ e,deriv (V.spin e) 0=b (.inl (faceSlot e)))
    (hShape:∀ a k:Fin 5,deriv
      (coherentShape V a (tetOpp a (shapePair k).1) (tetOpp a (shapePair k).2)) 0=b (.inr (a,k)))
    (c:ℝ) (dX D:Fin 5→Vec)
    (hInv:∀ i j,pair (covector (nativeFlagOf f) i) (dX j)+pair (D i) (edgeVector (nativeFlagOf f) j)=0)
    (hArea:∀ a b,a≠b→SameJet (geomArea (f:=nativeFlagOf f) c dX D a b) (faceSpin V a b))
    (hGram:∀ a b d,SameJet (geomGram (f:=nativeFlagOf f) c dX D a b d) (coherentGram V a b d)) :
    realVec b=nativeLocalMetric concreteNativeShape f (realVec (nativeRodVelocity f dX)) := by
  let p:=nativeRodVelocity f dX
  funext s
  cases s with
  | inl i=>
    obtain ⟨a,j,hij,ha,hFace⟩:=actual_area_face_rep_explicit f i
    have hActual:=((actual_intrinsic_area_shape_jets V c dX D hInv hArea hGram a).1 j).first.deriv
    have hSpinFace:faceSpin V a (tetOpp a j)=V.spin (triangleFace i) := by
      funext t
      have hEq:faceSpin V a (tetOpp a j) t=V.spin (tetFace a j) t := by simp [faceSpin,tetFace,ha]
      rw [hEq,hFace]
    rw [hSpinFace,hSpin,actual_faceSlot_triangle_explicit] at hActual
    have hMotion:=(native_intrinsic_motion_jet f dX a (.inl j)).deriv
    change deriv (fun t=>areaRead (fun k=>actualTetRod (nativeFlagOf f) dX a k t) j) 0=
      realReadout (tetBaseSquared (tetType (tetInc f a))) (fun k=>p (localTetRodIdx a k)) (.inl j) at hMotion
    have hR:realReadout (tetBaseSquared (tetType (tetInc f a))) (fun k=>p (localTetRodIdx a k)) (.inl j)=b (.inl i):=hMotion.symm.trans hActual
    have hC := actual_intrinsic_complex_area_row f a j (realVec p)
    rw [hij] at hC
    have hv:intrinsicLocalRods (realVec p) a=realVec (fun k=>p (localTetRodIdx a k)):=rfl
    rw [hv,concrete_intrinsic_real_cast,hR] at hC
    exact hC
  | inr s=>
    rcases s with ⟨a,k⟩
    have hActual:=((actual_intrinsic_area_shape_jets V c dX D hInv hArea hGram a).2 k).first.deriv
    rw [hShape] at hActual
    have hMotion:=(native_intrinsic_motion_jet f dX a (.inr k)).deriv
    change deriv (fun t=>shapeRead (fun i=>actualTetRod (nativeFlagOf f) dX a i t) k) 0=
      realReadout (tetBaseSquared (tetType (tetInc f a))) (fun j=>p (localTetRodIdx a j)) (.inr k) at hMotion
    have hR:realReadout (tetBaseSquared (tetType (tetInc f a))) (fun j=>p (localTetRodIdx a j)) (.inr k)=b (.inr (a,k)):=hMotion.symm.trans hActual
    change (b (.inr (a,k)):ℂ)=concreteNativeShape f (realVec p) (a,k)
    unfold concreteNativeShape
    have hv:intrinsicLocalRods (realVec p) a=realVec (fun j=>p (localTetRodIdx a j)):=rfl
    rw [hv,concrete_intrinsic_real_cast,hR]

#print axioms actual_native_real_boundary_metric_explicit
end
end LQG.Continuum.EPRLNativeSewnIncidence

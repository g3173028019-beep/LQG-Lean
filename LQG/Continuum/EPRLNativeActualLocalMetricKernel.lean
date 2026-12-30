import LQG.Continuum.EPRLNativeActualBoundaryMetric
import LQG.Continuum.EPRLNativeMetricTangent

/-! Original local attenuation/mixed probe geometric kernel now
lands in the exact real boundary metric map used by the sewn
physical 350-row Hessian. Neither the common dX nor its readout is
an additional hypothesis. -/
namespace LQG.Continuum.EPRLNativeSewnIncidence
noncomputable section
open LQG.SpinFoam EPRLNativeFixedAreaInverse EPRLNativeSchurLossAlgebra
open EPRLNativeWedgeDerivative EPRLNativeConormalRigidity EPRLNativeFullRealLoss
open EPRLNativeOriginalLinearizedEquations EPRLNativeFaceSinhJet
open EPRLNativeFluxGramReadout EPRLNativeFullChart EPRLTetraShapeReconstruction
open EPRLOriginalAngularLinearization EPRLOriginalGroupLinearization EPRLNativeMixedGroup
open scoped BigOperators Topology
set_option maxHeartbeats 500000

/-- The actual original local real attenuation and all independent
angular/free-node mixed probes force a true ten-rod geometric
boundary variation in the literal concrete chart. -/
theorem actual_native_local_metric_kernel (f:Fin 24)
    {N:NativeReference (nativeFlagOf f) (native_flagOf_mem f)}
    (V:VertexVariation N) (b:BoundaryDomain) (gamma:ℝ) (anchor:Tet)
    (hSpin:∀ e,deriv (V.spin e) 0=b (.inl (faceSlot e)))
    (hShape:∀ a k:Fin 5,deriv
      (coherentShape V a (tetOpp a (shapePair k).1) (tetOpp a (shapePair k).2)) 0=b (.inr (a,k)))
    (loss:iteratedDeriv 2 (V.vertexReal gamma) 0=0)
    (angular:∀ e:Face,∀ w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0)
    (group:∀ a:Tet,a≠anchor→∀ k:Fin 3,deriv (fun t=>nodeProbeValue gamma (nativeFrameCurve V t)
      (fun e=>V.spin e t) (fun e=>V.rays e t) (fun e=>V.front e t) (fun e=>V.back e t) a k) 0=0) :
    ∃ p:Fin 10→ℝ,realVec b=nativeLocalMetric concreteNativeShape f (realVec p) := by
  let J:=actual_native_faceSinhJet V gamma ((V.original_full_vertex_loss gamma).2.mp loss) angular
  have hClosed:∀ a:Tet,∀ k:Fin 3,deriv (EPRLNativeClosureTransport.charge V a k) 0=0 :=
    (actual_native_linearized_critical_equations V gamma anchor loss angular group).2
  obtain ⟨c,hc,dX,D,hInv,hGram,hArea,_⟩:=physical_geometric_readout_jets V J hClosed
  exact actual_native_real_boundary_metric f V b hSpin hShape c dX D hInv hArea hGram

#print axioms actual_native_local_metric_kernel
end
end LQG.Continuum.EPRLNativeSewnIncidence

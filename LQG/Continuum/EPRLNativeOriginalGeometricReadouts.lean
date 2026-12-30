import LQG.Continuum.EPRLNativeGeometricReadoutJet
import LQG.Continuum.EPRLNativeFaceSinhJet
import LQG.Continuum.EPRLNativeOriginalLinearizedEquations

namespace LQG.Continuum.EPRLNativeFluxGramReadout
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeFaceSinhJet
open LQG.Continuum.EPRLNativeOriginalLinearizedEquations
open LQG.Continuum.EPRLNativeClosureTransport
open LQG.Continuum.EPRLOriginalAngularLinearization
open LQG.Continuum.EPRLOriginalGroupLinearization
open LQG.Continuum.EPRLNativeMixedGroup
open scoped Topology
variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf}
  (V:VertexVariation R)

/-- The actual original normalized log real loss and all free original
mixed CP1 and common-group probes suffice for the simultaneous local
metric area and shape Gram reconstruction. No independent stationary
closure, matching, rapidity or spin readout is assumed. -/
theorem actual_original_geometric_readouts (gamma:ℝ) (anchor:Tet)
    (loss:iteratedDeriv 2 (V.vertexReal gamma) 0=0)
    (angular:∀ e:Face,∀ w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0)
    (group:∀ a:Tet,a≠anchor→∀ k:Fin 3,deriv (fun t=>nodeProbeValue gamma (nativeFrameCurve V t)
      (fun e=>V.spin e t) (fun e=>V.rays e t) (fun e=>V.front e t) (fun e=>V.back e t) a k) 0=0):
    ∃ c:ℝ,c≠0 ∧ ∃ dX D:Fin 5→Vec,
      (∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0) ∧
      (∀ a b d,SameJet (geomGram (f:=f) c dX D a b d) (coherentGram V a b d)) ∧
      (∀ a b,a≠b→SameJet (geomArea (f:=f) c dX D a b) (faceSpin V a b)) ∧
      (∀ a b d,a≠b→a≠d→SameJet (geomShape (f:=f) c dX D a b d) (coherentShape V a b d)) := by
  have ha:∀ e,V.alignTangent e := (V.original_full_vertex_loss gamma).2.mp loss
  let J:=actual_native_faceSinhJet V gamma ha angular
  have hcl := (actual_native_linearized_critical_equations V gamma anchor loss angular group).2
  exact physical_geometric_readout_jets V J hcl

#print axioms actual_original_geometric_readouts
end
end LQG.Continuum.EPRLNativeFluxGramReadout

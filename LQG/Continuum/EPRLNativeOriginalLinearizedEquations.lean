import LQG.Continuum.EPRLNativeClosureTransport
import LQG.Continuum.EPRLNativeBivectorDerivative

namespace LQG.Continuum.EPRLNativeOriginalLinearizedEquations
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLOriginalAngularLinearization
open LQG.Continuum.EPRLOriginalGroupLinearization
open LQG.Continuum.EPRLNativeMixedGroup
open LQG.Continuum.EPRLNativeBivectorMatching
open LQG.Continuum.EPRLNativeBivectorDerivative
open LQG.Continuum.EPRLNativeClosureTransport
open scoped Topology
variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf} (V:VertexVariation R)

/-- Literal original native mixed equations: zero full real attenuation
Hessian and zero independent original angular/four free node mixed
probes imply every physical face bivector first-order matching and
ALL five physical body closure derivatives, without assuming the
gauge-fixed anchor equation or exact nearby stationary alignment. -/
theorem actual_native_linearized_critical_equations (gamma:ℝ) (anchor:Tet)
    (loss:iteratedDeriv 2 (V.vertexReal gamma) 0=0)
    (angular:∀ e:Face,∀ w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0)
    (group:∀ a:Tet,a≠anchor→∀ k:Fin 3,deriv (fun t=>nodeProbeValue gamma (nativeFrameCurve V t)
      (fun e=>V.spin e t) (fun e=>V.rays e t) (fun e=>V.front e t) (fun e=>V.back e t) a k) 0=0) :
    (∀ e:Face,∀ i l:Fin 2,HasDerivAt (fun t=>
      (actualTransportedBivector (V.spin e t) (V.frames e.val.1 t) (V.front e t)+
        actualTransportedBivector (V.spin e t) (V.frames e.val.2 t) (V.back e t)) i l) 0 0) ∧
    ∀ a:Tet,∀ k:Fin 3,deriv (charge V a k) 0=0 := by
  have h:∀ e,V.alignTangent e := (V.original_full_vertex_loss gamma).2.mp loss
  have hm:∀ e:Face,∀ i l:Fin 2,HasDerivAt (fun t=>
      (actualTransportedBivector (V.spin e t) (V.frames e.val.1 t) (V.front e t)+
        actualTransportedBivector (V.spin e t) (V.frames e.val.2 t) (V.back e t)) i l) 0 0 :=
    fun e i l=>native_transported_bivector_matching V gamma e (h e) (angular e) i l
  have hOther:∀ a:Tet,a≠anchor→∀ k:Fin 3,deriv (charge V a k) 0=0 :=
    fun a ha k=>native_original_node_charge_radical_at V gamma loss a k (group a ha k)
  have hAnchor:=anchor_node_closure V anchor hOther hm
  refine ⟨hm,?_⟩
  intro a k
  by_cases ha:a=anchor
  · simpa [ha] using hAnchor k
  · exact hOther a ha k

#print axioms actual_native_linearized_critical_equations
end
end LQG.Continuum.EPRLNativeOriginalLinearizedEquations

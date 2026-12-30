import LQG.Continuum.EPRLNativeFaceSinhJet
import LQG.Continuum.EPRLNativeGeometricFirstJet

namespace LQG.Continuum.EPRLNativeMetricTangent
noncomputable section
open LQG.SpinFoam
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeConormalRigidity
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeRestRows
open LQG.Continuum.EPRLNativeWeightedRows
open LQG.Continuum.EPRLNativeGeometricFirstJet
open LQG.Continuum.EPRLNativeFaceSinhJet
open LQG.Continuum.EPRLOriginalAngularLinearization
open LQG.Continuum.EPRLOriginalGroupLinearization
open LQG.Continuum.EPRLNativeMixedGroup
open LQG.Continuum.EPRLNativeOriginalLinearizedEquations
open LQG.Continuum.EPRLNativeClosureTransport (charge)
open scoped Topology BigOperators
variable {f:Flag} {hf:f∈nativeFlags} {R:NativeReference f hf} (V:VertexVariation R)

theorem actual_faceCoeff_square (gamma:ℝ) (align:∀ e,V.alignTangent e)
    (mixed:∀ e w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0)
    (e:Face):
    (faceCoeff V (actual_native_faceSinhJet V gamma align mixed) e 0)^2=(1/46656:ℝ)^2 := by
  let J:=actual_native_faceSinhJet V gamma align mixed
  have hS:J.s e 0^2=pairSin f e.val.1 e.val.2^2:=actual_faceSinh_sq V gamma align mixed e
  have hA:W (f:=f) e.val.1*W (f:=f) e.val.2*pairSin f e.val.1 e.val.2=46656*V.spin e 0:=by
    rw [V.spin0]
    exact physical_area_weight f hf e.val.1 e.val.2 e.property
  have H:(W (f:=f) e.val.1*W (f:=f) e.val.2*J.s e 0)^2=(46656*V.spin e 0)^2:=by
    rw [←hA,mul_pow,mul_pow,hS]
    ring
  change (faceCoeff V J e 0)^2=_
  rw [faceCoeff,div_pow,H,mul_pow]
  field_simp [(V.spin_positive e).ne']

/-- Integrated actual native local rigidity endpoint: the literal
original real attenuation Hessian and original mixed CP1 plus four
free common-node probes force the original native physical conormal
two-form variation to be a TRUE geometric vertex variation. The
single physical determinant coefficient has the exact original
nonzero normalization, permitting both physical chirality signs.
No extra alignment, closure, bivector matching, shape projector or
conormal rank assumption is imposed on the physical variation. -/
theorem actual_native_metric_form_tangent (gamma:ℝ) (anchor:Tet)
    (loss:iteratedDeriv 2 (V.vertexReal gamma) 0=0)
    (angular:∀ e:Face,∀ w,deriv (fun t=>originalAngularProbe gamma (V.spin e t) (V.frames e.val.1 t)
      (V.frames e.val.2 t) (V.rays e t) (V.front e t) (V.back e t) w) 0=0)
    (group:∀ a:Tet,a≠anchor→∀ k:Fin 3,deriv (fun t=>nodeProbeValue gamma (nativeFrameCurve V t)
      (fun e=>V.spin e t) (fun e=>V.rays e t) (fun e=>V.front e t) (fun e=>V.back e t) a k) 0=0) :
    let J:=actual_native_faceSinhJet V gamma ((V.original_full_vertex_loss gamma).2.mp loss) angular
    ∃ c:ℝ,c^2=(1/46656:ℝ)^2 ∧ (∀ e:Face,faceCoeff V J e 0=c) ∧ ∃ dX D:Fin 5→Vec,
      (∀ i j,pair (covector f i) (dX j)+pair (D i) (edgeVector f j)=0) ∧
      ∀ e:Face,∀ l m:Fin 4,
        actualForm V J e l m 0=
          geometricScale f c dX 0*wedgeEntry (affineNormal f D e.val.1 0) (affineNormal f D e.val.2 0) l m ∧
        ∃ v:ℝ,HasDerivAt (actualForm V J e l m) v 0 ∧
          HasDerivAt (fun t=>geometricScale f c dX t*
            wedgeEntry (affineNormal f D e.val.1 t) (affineNormal f D e.val.2 t) l m) v 0 := by
  let hAlign:=((V.original_full_vertex_loss gamma).2.mp loss)
  let J:=actual_native_faceSinhJet V gamma hAlign angular
  have hClosed:∀ a:Tet,∀ k:Fin 3,deriv (charge V a k) 0=0 :=
    (actual_native_linearized_critical_equations V gamma anchor loss angular group).2
  obtain ⟨c,hc,hBase,dX,D,hInv,hJet⟩:=physical_weighted_form_is_geometric_with_coeff V J hClosed
  let e:Face:=⟨(0,1),by decide⟩
  have hSq:c^2=(1/46656:ℝ)^2:=by
    rw [←hBase e]
    exact actual_faceCoeff_square V gamma hAlign angular e
  exact ⟨c,hSq,hBase,dX,D,hInv,hJet⟩

#print axioms actual_faceCoeff_square
#print axioms actual_native_metric_form_tangent
end
end LQG.Continuum.EPRLNativeMetricTangent

import LQG.Continuum.EPRLNativeFullMatrixBridge

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeVertexHessian
open LQG.Continuum.EPRLNativeSewnIncidence
open LQG.Continuum.EPRLNativeSchurLossAlgebra
open LQG.Continuum.EPRLNativeFixedAreaInverse
open Matrix Finset Complex
open scoped Matrix BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

/-- The actual real metric path's full 79-coordinate Hessian
response equals the physical Schur response once the true mixed
internal gradient vanishes. This uses the checked actual 44-block
inverse, rather than a premise asserting the Schur derivative. -/
theorem actual_stationary_metric_Schur (S:CriticalConfiguration)(B:NativeBoundaryChart S)(f:Flag)
    (gamma:ℝ)(v:FullLocalDomain)(hA:IsUnit (fullHuu S B f gamma))
    (hin:∀ p:LieDomain,fullH S B f gamma v (0,p)=0)(i:LocalSlot):
    (physicalLocalSchur S B f gamma*ᵥrealVec v.1) i=
      fullH S B f gamma v (bDirection i) := by
  let A:=fullHuu S B f gamma
  let P:=fullHub S B f gamma
  let R:=fullHbu S B f gamma
  let D:=fullHbb S B f gamma
  let u:Fin 44→ℂ:=realVec (internalBasis.equivFun v.2)
  let b:LocalSlot→ℂ:=realVec v.1
  let z:Fin 44⊕LocalSlot→ℝ:=Sum.elim (internalBasis.equivFun v.2) v.1
  have hv:coordinateDirection z=v:=by
    apply Prod.ext
    · rfl
    · exact internalBasis.equivFun.symm_apply_apply v.2
  have hz:realVec z=Sum.elim u b:=by funext j;cases j <;> rfl
  have hm(j:Fin 44⊕LocalSlot):(fromBlocks A P R D*ᵥSum.elim u b) j=
      fullH S B f gamma v (fullDirection j):=by
    rw [←hz]
    change (fullBlock S B f gamma*ᵥrealVec z) j=_
    rw [fullBlock_eval,hv]
  have hU : A*ᵥu+P*ᵥb=0:=by
    funext j
    have h:=hm (.inl j)
    rw [Matrix.fromBlocks_mulVec] at h
    change (A*ᵥu+P*ᵥb) j=fullH S B f gamma v (0,internalBasis j) at h
    exact h.trans (hin _)
  have hl: A*ᵥu= A*ᵥ(-(A⁻¹*ᵥ(P*ᵥb))) := by
    rw [Matrix.mulVec_neg,Matrix.mulVec_mulVec,A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA),Matrix.one_mulVec]
    exact eq_neg_of_add_eq_zero_left hU
  have hu:u=-(A⁻¹*ᵥ(P*ᵥb)):=(Matrix.mulVec_injective_iff_isUnit.mpr hA) hl
  have hLift:Sum.elim u b=lift A P b:=by rw [hu];rfl
  have h:=hm (.inr i)
  rw [hLift,stationary_lift_rows A P R D hA b] at h
  exact h

/-- Complex-linear chart of the ten actual native squared rods,
assembled from the already verified real Heron and intrinsic
cofactor five-Gram derivatives. -/
def nativeMetricLinear (f:Fin 24):Selected→ₗ[ℂ] LocalVector where
  toFun:=nativeLocalMetric concreteNativeShape f
  map_add':=concrete_local_add f
  map_smul':=concrete_local_smul f

theorem actual_native_metric_basis (Q:LocalQ)(f:Fin 24)(p:Selected)(i:LocalSlot):
    (Q*ᵥnativeLocalMetric concreteNativeShape f p) i=
      ∑ j:Fin 10,p j*(Q*ᵥnativeLocalMetric concreteNativeShape f (Pi.single j 1)) i:=by
  have hp:p=∑ j:Fin 10,p j • Pi.single j (1:ℂ):=by
    funext k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,mul_ite,mul_one,mul_zero]
    simp
  have hl: nativeLocalMetric concreteNativeShape f p=
      ∑ j:Fin 10,p j • nativeLocalMetric concreteNativeShape f (Pi.single j 1):=by
    let L:=nativeMetricLinear f
    change L p=∑ j:Fin 10,p j • L (Pi.single j 1)
    conv_lhs=>rw [hp]
    simp only [map_sum,map_smul]
  rw [hl,Matrix.mulVec_sum]
  simp_rw [Matrix.mulVec_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

#print axioms actual_stationary_metric_Schur
#print axioms actual_native_metric_basis
end
end LQG.Continuum.EPRLNativeFullChart

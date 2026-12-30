import LQG.Continuum.EPRLNativeFullChartVariation

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeVertexHessian
open LQG.Continuum.EPRLNativeFullRealLoss
open Complex Matrix Filter Finset
open scoped Matrix Topology BigOperators
set_option maxHeartbeats 400000

theorem actual_full_internal_gradient (S:CriticalConfiguration) (B:NativeBoundaryChart S)
    (f:Flag) (gamma:ℝ) (one:∀ e,S.D.twoSpin e=1)
    (hclose:∀ a k,(∑ e:Face,if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.front e)
      else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0)=0):
    ∀ p:LieDomain,fderiv ℝ (physicalLocalAction S B f gamma) 0 (0,p)=0:=by
  have hcl : ∀ i k,∑e,nativeWeight f e*nodeComponent S.D i k e=0 := by
    intro i k
    have hc := hclose i k
    have he (e:Face) : nativeWeight f e*nodeComponent S.D i k e =
        2*(if e.val.1=i then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.front e)
        else if e.val.2=i then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0) := by
      rw [split_component]
      change nativeWeight f e*((if e.val.1=i then boundaryAxis k (S.D.front e) else 0)+
        (if e.val.2=i then boundaryAxis k (S.D.back e) else 0))=_
      by_cases h1:e.val.1=i
      · have h2:e.val.2≠i := by rw [←h1]; exact e.property.ne'
        simp [nativeWeight,h1,h2];ring
      · by_cases h2:e.val.2=i
        · simp [nativeWeight,h1,h2];ring
        · simp [nativeWeight,h1,h2]
    simp only [he,←mul_sum,hc,mul_zero]
  have hg:=weighted_gradient_zero S (nativeWeight f) gamma one hcl
  intro p
  have hF := (physicalLocalAction_smooth S B f gamma one).differentiableAt (by decide)
  have hG := (weighted_action_smooth S (nativeWeight f) (fun _=>gamma/2)).differentiableAt (by decide)
  have e:(fun t:ℝ=>physicalLocalAction S B f gamma (0+t • ((0:BoundaryDomain),p)))=
      (fun t:ℝ=>weightedAction S (nativeWeight f) (fun _=>gamma/2) (0+t • p)):=by
    funext t
    rw [zero_add,zero_add]
    have he:t • ((0:BoundaryDomain),p)=(0,t • p):=Prod.ext (by simp) rfl
    rw [he,physical_internal_restriction S B f gamma one]
  have h1:=slope_readout hF ((0:BoundaryDomain),p)
  have h2:=slope_readout hG p
  rw [e] at h1
  rw [←h1,h2,hg]
  rfl

#print axioms actual_full_internal_gradient
end
end LQG.Continuum.EPRLNativeFullChart

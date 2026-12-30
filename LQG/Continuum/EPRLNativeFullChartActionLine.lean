import LQG.Continuum.EPRLNativeFullChartVariation

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open Complex Filter Matrix
open scoped Topology Matrix ComplexConjugate
set_option maxHeartbeats 400000

variable {f:Flag} {hf:f∈nativeFlags} (S:CriticalConfiguration)
  (hframe:S.D.frame=nativeFrame f hf)
  (hclose:∀ a k,(∑ e:Face,if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.front e)
      else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0)=0)

/-- Literal full local complex action along the actual original
variation, retaining the SAME constant physical reference denominator
at all t. This is the branch used for the native mixed Hessian. -/
theorem fullChartVariation_action (B:NativeBoundaryChart S) (v:FullLocalDomain)
    (gamma t:ℝ):
    let V:=fullChartVariation S hframe hclose B v
    physicalLocalAction S B f gamma (t•v)=
      ∑ e:Face,fixedReferenceLog gamma (V.spin e t) (referenceKernel S gamma e)
        ((V.endA e t,V.endB e t),(V.front e t,V.back e t)) := by
  unfold physicalLocalAction physicalLocalWedge
  apply Finset.sum_congr rfl
  intro e _
  rw [fullChartVariation_ends S hframe hclose B v e t]
  rfl

/-- True real attenuation of the same full chart and actual physical
area and shape variations. No phase or normalization is replaced. -/
theorem fullChartVariation_real_line (B:NativeBoundaryChart S) (v:FullLocalDomain)
    (gamma:ℝ) (one:∀ e,S.D.twoSpin e=1) (t:ℝ):
    (physicalLocalAction S B f gamma (t•v)).re=
      (fullChartVariation S hframe hclose B v).vertexReal gamma t := by
  let V:=fullChartVariation S hframe hclose B v
  let E:Face→ℂ:=fun e=>fixedReferenceLog gamma (V.spin e t) (referenceKernel S gamma e)
    ((V.endA e t,V.endB e t),(V.front e t,V.back e t))
  have hE:physicalLocalAction S B f gamma (t•v)=∑ e:Face,E e :=
    fullChartVariation_action S hframe hclose B v gamma t
  have hSum:(∑ e:Face,E e).re=∑ e:Face,(E e).re :=
    map_sum Complex.reCLM E Finset.univ
  rw [hE,hSum]
  unfold VertexVariation.vertexReal
  apply Finset.sum_congr rfl
  intro e _
  exact fixedReferenceLog_real gamma (V.spin e t) (referenceKernel S gamma e)
    ((V.endA e t,V.endB e t),(V.front e t,V.back e t)) (referenceKernel_unit S gamma e one)

#print axioms fullChartVariation_action
#print axioms fullChartVariation_real_line
end
end LQG.Continuum.EPRLNativeFullChart

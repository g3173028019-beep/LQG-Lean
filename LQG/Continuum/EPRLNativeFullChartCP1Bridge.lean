import LQG.Continuum.EPRLNativeCP1RayRetraction
import LQG.Continuum.EPRLNativeFullChartActionLine

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeFullRealLoss
open LQG.Continuum.EPRLNativeFullLocalAction
open LQG.Continuum.EPRLOriginalFixedReferenceLog
open LQG.Continuum.EPRLOriginalMixedProbe
open scoped Topology

variable {f:Flag} {hf:f∈nativeFlags} (S:CriticalConfiguration)
  (hframe:S.D.frame=nativeFrame f hf)
  (hclose:∀ a k,(∑ e:Face,if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.front e)
      else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0)=0)

theorem fullChartVariation_refK (B:NativeBoundaryChart S) (v:FullLocalDomain)
    (gamma:ℝ) (e:Face):
    refK (fullChartVariation S hframe hclose B v) gamma e=referenceKernel S gamma e := by
  have h:=fullChartVariation_ends S hframe hclose B v e 0
  rw [zero_smul,localEnds_zero] at h
  exact congrArg (actualKernel gamma) h.symm

/-- Actual arbitrary CP1 homogeneous-ray probe of the full local
chart is exactly the original physical variation's ray probe, with
the very same fixed reference denominator. -/
theorem fullChartVariation_cp1_wedge (B:NativeBoundaryChart S) (v:FullLocalDomain)
    (gamma:ℝ) (e:Face) (w:Spinor) (t s:ℝ):
    actualCP1Wedge S B f gamma e (t•v) w s=
      angularWedge (fullChartVariation S hframe hclose B v) gamma e w t s := by
  unfold angularWedge actualCP1Wedge angularData
  rw [fullChartVariation_refK S hframe hclose B v gamma e]
  unfold fullChartVariation chartLineTetra localEnds
  simp only [←fullMovingFrame_adjoint,adj_action]

#print axioms fullChartVariation_refK
#print axioms fullChartVariation_cp1_wedge
end
end LQG.Continuum.EPRLNativeFullChart

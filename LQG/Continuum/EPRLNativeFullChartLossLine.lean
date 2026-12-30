import LQG.Continuum.EPRLNativeFullChartActionLine
import LQG.Continuum.EPRLNativeFullChart

namespace LQG.Continuum.EPRLNativeFullChart
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open LQG.Continuum.EPRLNativeWedgeDerivative
open LQG.Continuum.EPRLNativeNodeClosure
open LQG.Continuum.EPRLNativeFullRealLoss
open Complex Finset
open scoped BigOperators
set_option maxHeartbeats 300000

theorem actual_full_loss_line {f:Flag} {hf:f∈nativeFlags} (S:CriticalConfiguration)
    (hframe:S.D.frame=nativeFrame f hf)
    (hclose:∀ a k,(∑ e:Face,if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.front e)
      else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0)=0)
    (B:NativeBoundaryChart S) (gamma:ℝ) (one:∀ e,S.D.twoSpin e=1) (v:FullLocalDomain):
    (fullH S B f gamma v v).re=iteratedDeriv 2 ((fullChartVariation S hframe hclose B v).vertexReal gamma) 0:=by
  have he:(fun t:ℝ=>(physicalLocalAction S B f gamma (t • v)).re)=
      (fullChartVariation S hframe hclose B v).vertexReal gamma:=
    funext (fullChartVariation_real_line S hframe hclose B v gamma one)
  have h:=component_diagonal (physicalLocalAction_smooth S B f gamma one) v Complex.reCLM
  change deriv (deriv (fun t:ℝ=>(physicalLocalAction S B f gamma (t • v)).re)) 0=_ at h
  rw [he] at h
  exact h.symm.trans (by simp only [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_zero])

theorem actual_full_loss_nonpositive {f:Flag} {hf:f∈nativeFlags} (S:CriticalConfiguration)
    (hframe:S.D.frame=nativeFrame f hf)
    (hclose:∀ a k,(∑ e:Face,if e.val.1=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.front e)
      else if e.val.2=a then physicalArea f e.val.1 e.val.2*boundaryAxis k (S.D.back e) else 0)=0)
    (B:NativeBoundaryChart S) (gamma:ℝ) (one:∀ e,S.D.twoSpin e=1) (v:FullLocalDomain):
    (fullH S B f gamma v v).re≤0 := by
  rw [actual_full_loss_line S hframe hclose B gamma one]
  exact ((fullChartVariation S hframe hclose B v).original_full_vertex_loss gamma).1

#print axioms actual_full_loss_line
#print axioms actual_full_loss_nonpositive
end
end LQG.Continuum.EPRLNativeFullChart

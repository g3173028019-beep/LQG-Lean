import LQG.SpinFoam.RepairCompactBoostDerivativeRaw
import LQG.SpinFoam.RepairCompactChartUnitary
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The compact uniform derivative step for the original principal
boost. Pointwise derivatives of jointly continuous compact wave families
become Hilbert derivatives using the actual Haar embedding. -/
noncomputable section
namespace LQG.SpinFoam.CompactBoostDerivative
open Complex Matrix Finset MeasureTheory Filter
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.CompactCarrier
open scoped Topology InnerProductSpace
set_option maxHeartbeats 350000

theorem compact_deriv (F D:ℝ→FunSpace)
    (hD:Continuous D) (h:∀ t g,HasDerivAt (fun s:ℝ=>F s g) (D t g) t)
    (t:ℝ):HasDerivAt F (D t) t:=by
  have eq(s:ℝ):F s= F 0+∫ v in 0..s,D v:=by
    ext g
    change F s g=F 0 g+(∫ v in 0..s,D v) g
    have he: (∫ v in 0..s,D v) g=∫ v in 0..s,D v g:=by
      exact ((ContinuousMap.evalCLM ℂ g).intervalIntegral_comp_comm
        (hD.intervalIntegrable (μ:=volume) 0 s)).symm
    rw [he,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _=>h v g)]
    · ring
    · exact ((ContinuousMap.evalCLM ℂ g).continuous.comp hD).intervalIntegrable 0 s
  rw [show F=(fun s=>F 0+∫ v in 0..s,D v) from funext eq]
  exact (intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable 0 t)
    hD.stronglyMeasurable.stronglyMeasurableAtFilter hD.continuousAt).const_add _

/-- Actual bounded Haar map transports the entire compact derivative
in the norm topology, not just weak scalar matrix coefficients. -/
theorem actual_compact_hilbert_deriv(F D:ℝ→FunSpace)
    (hD:Continuous (fun z:ℝ×SU2=>D z.1 z.2))
    (h:∀ t g,HasDerivAt (fun s:ℝ=>F s g) (D t g) t)
    (t:ℝ):HasDerivAt (fun s:ℝ=>embedding (F s)) (embedding (D t)) t:=by
  have hc:Continuous D:=ContinuousMap.continuous_of_continuous_uncurry _ hD
  have hF:=compact_deriv F D hc h t
  exact (embedding.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hF

#print axioms actual_compact_hilbert_deriv
end LQG.SpinFoam.CompactBoostDerivative

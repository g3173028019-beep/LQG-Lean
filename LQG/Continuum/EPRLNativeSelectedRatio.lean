import LQG.Continuum.EPRLNativeSelectedRatioScalar
import LQG.Continuum.EPRLNativeRelativeGramSmooth
namespace LQG.Continuum.EPRLNativeSelectedRatio
noncomputable section
open LQG.SpinFoam LQG.SpinFoam.GroupHessian
open Complex Filter Matrix
open scoped Topology Matrix ComplexConjugate
set_option maxHeartbeats 400000
def actualSelectedRatio (q0:ℝ) (X Y:Frame):ℝ := selectRatio q0 (coshBetween X Y)
lemma gram_trace_real (G:Frame) : (boostGram G).trace=(((boostGram G).trace.re):ℂ) := by
  have h:=hermitianFour_trace (normalAt G)
  rw [normal_at_recovers G] at h
  rw [h]
  simp [Complex.mul_re]

lemma actual_selected_ratio_trace (q0:ℝ) (X Y:Frame) (hc:1<coshBetween X Y) :
    (boostGram (X⁻¹*Y)).trace=
      (actualSelectedRatio q0 X Y:ℂ)+(actualSelectedRatio q0 X Y:ℂ)⁻¹ := by
  have hr:=selected_ratio_trace q0 (coshBetween X Y) hc
  have hRe : (boostGram (X⁻¹*Y)).trace.re =
      actualSelectedRatio q0 X Y+(actualSelectedRatio q0 X Y)⁻¹ := by
    change (boostGram (X⁻¹*Y)).trace.re = selectRatio q0 (coshBetween X Y) +
        (selectRatio q0 (coshBetween X Y))⁻¹
    rw [hr]
    unfold coshBetween
    ring
  rw [gram_trace_real,hRe,Complex.ofReal_add,Complex.ofReal_inv]

theorem actual_selected_ratio_C2 {X Y:ℝ→Frame}
    (hX:∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0)
    (hY:∀ a b,ContDiffAt ℝ 2 (fun t=>(Y t).val a b) 0)
    (hc:1<coshBetween (X 0) (Y 0)) (q0:ℝ) :
    ContDiffAt ℝ 2 (fun t=>actualSelectedRatio q0 (X t) (Y t)) 0 := by
  exact selectRatio_C2 (relative_cosh_C2 hX hY) hc q0

/-- The exact noncollapsed relative Gram branch is chosen by the
actual reference eigenratio, stays genuinely positive and simple
and satisfies the original characteristic equation and signed angle. -/
theorem actual_selected_ratio_chart {X Y:ℝ→Frame}
    (hX:∀ a b,ContDiffAt ℝ 2 (fun t=>(X t).val a b) 0)
    (hY:∀ a b,ContDiffAt ℝ 2 (fun t=>(Y t).val a b) 0)
    (q0:ℝ) (hq0:0<q0) (hc:1<coshBetween (X 0) (Y 0))
    (hbase:coshBetween (X 0) (Y 0)=Real.cosh (Real.log q0)) :
    actualSelectedRatio q0 (X 0) (Y 0)=q0 ∧
    ContDiffAt ℝ 2 (fun t=>actualSelectedRatio q0 (X t) (Y t)) 0 ∧
    ∀ᶠ t in 𝓝 0,let q:=actualSelectedRatio q0 (X t) (Y t)
      0<q ∧ q≠1 ∧ (boostGram ((X t)⁻¹*(Y t))).trace=(q:ℂ)+(q:ℂ)⁻¹ ∧
      Real.log q=ratioSign q0*Real.arcosh (coshBetween (X t) (Y t)) := by
  refine ⟨selected_ratio_base q0 _ hq0 hbase,actual_selected_ratio_C2 hX hY hc q0,?_⟩
  have hC : ContinuousAt (fun t : ℝ => coshBetween (X t) (Y t)) 0 :=
    (relative_cosh_C2 hX hY).continuousAt
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), 1 < coshBetween (X t) (Y t) :=
    hC.eventually (eventually_gt_nhds hc)
  filter_upwards [he] with t ht
  exact ⟨selectRatio_pos _ _,selectRatio_ne_one _ _ ht,actual_selected_ratio_trace _ _ _ ht,selectRatio_log _ _⟩

#print axioms actual_selected_ratio_trace
#print axioms actual_selected_ratio_chart

end
end LQG.Continuum.EPRLNativeSelectedRatio

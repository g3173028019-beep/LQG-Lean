import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Real

/-! # Local spectral-window bounds exclude singular mass
A bound μ(B̄(x,r))≤c r at every center in K, uniformly for small
r, implies the restricted law is absolutely continuous with respect
to ordinary Lebesgue measure. The use of the one-dimensional
Hausdorff measure handles arbitrary Borel null sets, not only atoms. -/
namespace LQG.Phenomenology.DensityMeasure
open MeasureTheory MeasureTheory.Measure Real Metric Filter Set
open scoped Topology ENNReal
noncomputable section

theorem ac_of_window {μ:Measure ℝ}[IsFiniteMeasure μ]{K:Set ℝ}(hK:MeasurableSet K)
    {δ c:ℝ}(hd:0<δ)(hc:0<c)(hb:∀ x ∈ K, ∀ (r : ℝ), (0 < r) → (r < δ) → μ.real (closedBall x r) ≤ c*r):
    μ.restrict K ≪ volume:=by
  let C:=ENNReal.ofReal c
  let ν:=C⁻¹ • μ.restrict K
  have cp:C≠0:=ENNReal.ofReal_ne_zero_iff.mpr hc
  have cf:C≠∞:=ENNReal.ofReal_ne_top
  have hle:ν≤(volume:Measure ℝ):=by
    rw [←hausdorffMeasure_real]
    apply le_hausdorffMeasure 1 ν (ENNReal.ofReal (δ/2)) (ENNReal.ofReal_pos.mpr (by positivity))
    intro s hs
    have hf:Metric.ediam s≠∞:=ne_of_lt (lt_of_le_of_lt hs ENNReal.ofReal_lt_top)
    have hsmall:diam s<δ:=by
      have h':=ENNReal.toReal_mono ENNReal.ofReal_ne_top hs
      rw [ENNReal.toReal_ofReal (by positivity)] at h';change (Metric.ediam s).toReal<δ;linarith
    rw [ENNReal.rpow_one,show ν s=C⁻¹*(μ (s∩K)) by rw [show ν=C⁻¹ • μ.restrict K from rfl,smul_apply,Measure.restrict_apply' hK];rfl]
    rcases (s∩K).eq_empty_or_nonempty with hh|⟨x,hx⟩
    · simp [hh]
    have hwin:μ.real (s∩K)≤c*diam s:=by
      apply le_of_tendsto_of_tendsto (f:=(fun _:ℝ=>μ.real (s∩K))) (g:=(fun r:ℝ=>c*r)) (b:=(𝓝[>] (diam s))) tendsto_const_nhds
        (tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds))
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hsmall)] with r hr h'R
      have hr':diam s<r:=hr
      apply (measureReal_mono (s₂:=closedBall x r) (fun y hy=>?_) : μ.real (s∩K)≤μ.real (closedBall x r)).trans (hb x hx.2 r ((diam_nonneg).trans_lt hr') h'R)
      exact (dist_le_diam_of_mem' hf hy.1 hx.1).trans hr'.le
    have h:=ENNReal.ofReal_le_ofReal hwin
    rw [ofReal_measureReal (measure_ne_top μ (s∩K)),ENNReal.ofReal_mul hc.le,show ENNReal.ofReal (diam s)=Metric.ediam s from ENNReal.ofReal_toReal hf] at h
    have hm:C⁻¹ * μ (s∩K) ≤ C⁻¹*(C*Metric.ediam s):=by gcongr
    exact hm.trans_eq (by rw [←mul_assoc,ENNReal.inv_mul_cancel cp cf,one_mul])
  exact (Measure.absolutelyContinuous_smul (ENNReal.inv_ne_zero.mpr cf)).trans (Measure.absolutelyContinuous_of_le hle)

end
end LQG.Phenomenology.DensityMeasure
#print axioms LQG.Phenomenology.DensityMeasure.ac_of_window

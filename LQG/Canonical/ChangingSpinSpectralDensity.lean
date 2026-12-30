import LQG.Canonical.ChangingSpinStieltjes
import Mathlib.MeasureTheory.Measure.Hausdorff
/-! The bare graph has no singular spectral weight: a finite scalar
measure realizing the true resolvent Stieltjes formula is dominated
by an explicit multiple of Lebesgue measure. The density estimate here
is a conservative covering bound, not a computation of its shape. -/
namespace LQG.Canonical.ChangingSpinTree
noncomputable section
open MeasureTheory MeasureTheory.Measure Set EMetric
open Metric
open scoped ENNReal
def scale:ℝ≥0∞:=ENNReal.ofReal (dn/2)
theorem domination(g:ℝ)(μ:Measure ℝ)[IsFiniteMeasure μ](her:Stieltjes g μ):
    scale • μ≤volume:=by
  rw [←hausdorffMeasure_real]
  apply le_hausdorffMeasure 1 _ 1 (by norm_num)
  intro s hs
  rw [ENNReal.rpow_one,Measure.smul_apply,smul_eq_mul]
  have fd:ediam s≠⊤:=ne_top_of_le_ne_top (by norm_num) hs
  have dp:0<dn:=by unfold dn;positivity
  have fs:scale*μ s≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  apply (ENNReal.toReal_le_toReal fs fd).mp
  rw [ENNReal.toReal_mul,scale,ENNReal.toReal_ofReal (by positivity)]
  change dn/2*μ.real s≤(ediam s).toReal
  rcases s.eq_empty_or_nonempty with rfl|⟨c,hc⟩
  · simp
  by_contra! neg
  let r:=((ediam s).toReal+dn/2*μ.real s)/2
  have lt:(ediam s).toReal<r:=by dsimp [r];linarith only [neg]
  have pos:0<r:=ENNReal.toReal_nonneg.trans_lt lt
  have sub:s⊆Icc (c-r) (c+r):=by
    intro t ht
    have b:=ENNReal.toReal_mono fd (edist_le_ediam_of_mem ht hc)
    rw [←dist_edist,Real.dist_eq] at b
    have v:=abs_le.mp b;constructor <;> linarith [v.1,v.2]
  have ib:=interval_bound g μ her c pos
  have mm:=measureReal_mono (μ:=μ) sub
  dsimp [r] at ib mm
  nlinarith only [mul_le_mul_of_nonneg_left mm dp.le,ib,neg]
theorem bare_ac(g:ℝ)(μ:Measure ℝ)[IsFiniteMeasure μ](her:Stieltjes g μ):μ≪volume:=by
  intro s hs
  have h:scale*μ s=0:=by
    have le:=(domination g μ her) s
    simpa only [Measure.smul_apply,smul_eq_mul,hs,nonpos_iff_eq_zero] using le
  exact (mul_eq_zero.mp h).resolve_left (ENNReal.ofReal_ne_zero_iff.mpr (by unfold dn;positivity))
#print axioms domination
#print axioms bare_ac
end
end LQG.Canonical.ChangingSpinTree

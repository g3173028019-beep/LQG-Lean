import LQG.Canonical.ChangingSpinPoissonDomination
import LQG.Canonical.ChangingSpinMassInversion
namespace LQG.Canonical.ChangingSpinTree.PoissonOrder
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Interval
theorem band_compare (μ ν:Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (aμ:μ≪volume) (aν:ν≪volume) {K a b:ℝ} (lt:a<b)
    (h:∀n x,x∈Icc a b→response μ (LQG.Phenomenology.DensityInversion.height n) x≤
      K*response ν (LQG.Phenomenology.DensityInversion.height n) x) :
    μ.real (Ioo a b)≤K*ν.real (Ioo a b):=by
  have x:=measured_band μ aμ a b lt
  have y:=(measured_band ν aν a b lt).const_mul K
  have le(n:ℕ): (∫c in a..b,response μ (LQG.Phenomenology.DensityInversion.height n) c)≤
      K*(∫c in a..b,response ν (LQG.Phenomenology.DensityInversion.height n) c):=by
    let r:=LQG.Phenomenology.DensityInversion.height n
    have hr:0<r:=LQG.Phenomenology.DensityInversion.height_pos n
    rw [←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on lt.le ((continuous_response μ hr).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_response ν hr)).intervalIntegrable _ _) (h n)
  have p:=le_of_tendsto_of_tendsto' x y le
  exact (le_of_mul_le_mul_right (by simpa only [mul_assoc] using p) Real.pi_pos)
#print axioms band_compare
end
end LQG.Canonical.ChangingSpinTree.PoissonOrder

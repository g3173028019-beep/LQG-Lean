import LQG.Canonical.WilsonVacuumMoments

/-! A quantitative small-identity cap bound for the actual fundamental Wilson
trace under normalized Haar, from the matrix Weyl formula (not an independence
or small-ball postulate). The sufficient O(ε) bound is not advertised as the
sharp O(ε^{3/2}) asymptotic. -/
noncomputable section
namespace LQG.Canonical.Plaquette
open LQG.Kinematics.Graph LQG.Continuum.MatrixClass MeasureTheory Set Real

def capTest (ε x : ℝ) := ε / (ε+max 0 (1-x))
theorem cap_cont {ε:ℝ} (hε:0<ε) : Continuous (capTest ε) := by
  unfold capTest
  apply Continuous.div continuous_const _ (fun x=>ne_of_gt (add_pos_of_pos_of_nonneg hε (le_max_left _ _)))
  fun_prop

theorem cap_weyl {ε:ℝ} (hε:0<ε) : ∫ g,capTest ε (su2HalfTr g) ∂H ≤ 4*ε := by
  rw [canonical_weyl _ (cap_cont hε)]
  have fcont : Continuous (fun θ:ℝ=>capTest ε (cos θ)*sin θ^2) :=
    ((cap_cont hε).comp continuous_cos).mul (continuous_sin.pow _)
  have point (θ : ℝ) : capTest ε (cos θ)*sin θ^2≤2*ε := by
    have h0 : 0≤1-cos θ := sub_nonneg.mpr (cos_le_one _)
    have hd : 0<ε+(1-cos θ) := add_pos_of_pos_of_nonneg hε h0
    rw [capTest,max_eq_right h0,div_mul_eq_mul_div,div_le_iff₀ hd]
    have hs : sin θ^2 ≤2*(1-cos θ) := by nlinarith [sin_sq_add_cos_sq θ,sq_nonneg (1-cos θ)]
    nlinarith [mul_le_mul_of_nonneg_left hs hε.le,sq_nonneg ε]
  have hi := intervalIntegral.integral_mono_on (μ:=volume) (show 0≤2*Real.pi by positivity)
    (fcont.intervalIntegrable 0 (2*Real.pi)) (intervalIntegrable_const (c:=2*ε)) (fun θ _=>point θ)
  calc
    _ ≤ (1/Real.pi)*(∫ _θ in (0:ℝ)..2*Real.pi,2*ε) := mul_le_mul_of_nonneg_left hi (by positivity)
    _ = _ := by rw [intervalIntegral.integral_const]; simp; field_simp; ring

def identityCap (ε:ℝ) := {g:SU2 | 1-halfTrace g ≤ ε}
theorem cap_measurable (ε:ℝ) : MeasurableSet (identityCap ε) := by
  simp only [identityCap,measured_half]
  exact (isClosed_le (continuous_const.sub continuous_su2HalfTr) continuous_const).measurableSet

theorem cap_probability {ε:ℝ} (hε:0<ε) : H.real (identityCap ε) ≤ 8*ε := by
  let f:=fun g:SU2=>capTest ε (su2HalfTr g)
  have hc : Continuous f := (cap_cont hε).comp continuous_su2HalfTr
  have h0 : ∀ g,0 ≤ f g := fun g => div_nonneg hε.le (add_nonneg hε.le (le_max_left _ _))
  have hm := mul_meas_ge_le_integral_of_nonneg (μ:=H) (ae_of_all _ h0)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) (1/2)
  have sub : identityCap ε ⊆ {g|1/2≤f g} := by
    intro g hg
    have hx : 1-su2HalfTr g≤ε := by simpa only [identityCap,Set.mem_setOf_eq,measured_half] using hg
    change (1:ℝ)/2 ≤ ε/(ε+max 0 (1-su2HalfTr g))
    rw [le_div_iff₀ (add_pos_of_pos_of_nonneg hε (le_max_left _ _))]
    linarith [max_le hε.le hx]
  have := measureReal_mono (μ:=H) sub
  linarith [cap_weyl hε]

#print axioms cap_probability
end LQG.Canonical.Plaquette

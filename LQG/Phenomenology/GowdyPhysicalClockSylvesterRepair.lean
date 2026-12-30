import LQG.Phenomenology.GowdyPhysicalClockBandRepair
import LQG.Phenomenology.GowdyPhysicalClockSylvesterFlowRepair
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual positive-band physical-clock Sylvester integral of the
Scheme-A Gowdy scattering note. The interacting and free bands are
distinct Hilbert spaces throughout. The operator integral is a true
Bochner norm integral, not a formal infinite expression. -/
namespace LQG.Phenomenology.GowdyPhysicalClockSylvesterRepair
open GowdyPhysicalClockBandRepair
open GowdyPhysicalClockJacobianRepair (clock clock_pos)
open GowdyPhysicalClockSylvesterFlowRepair
open MeasureTheory Set Filter NormedSpace
open scoped Topology
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
set_option maxHeartbeats 500000

lemma real_exp_flow (H : E →L[ℂ] E) (r : ℝ) :
    exp ((r:ℂ) • (-H)) = exp ((-r:ℝ) • H) := by
  congr 1
  rw [smul_neg,neg_smul] <;> rfl

variable (γ b b0 : ℝ) (A : E →L[ℂ] E) (A0 : F →L[ℂ] F)
variable (hγ : 0<γ) (hb : b<0) (hb0 : b0<0)
variable (hA : IsSelfAdjoint A) (hA0 : IsSelfAdjoint A0)
variable (hband : ∀ lam∈spectrum ℝ A,lam≤b)
variable (hband0 : ∀ lam∈spectrum ℝ A0,lam≤b0)

local notation "H" => bandClock γ A
local notation "H₀" => bandClock γ A0
local notation "hgap" => clock γ b+clock γ b0

include hγ hb hb0 hA hA0 hband hband0

/-- True physical band decay of the actual two-sided propagator. The
exponent uses the sum of the two actual strictly positive frequencies. -/
theorem actual_sylvester_flow_decay (B : F →L[ℂ] E) (r : ℝ) (hr : 0≤r) :
    ‖flow H H₀ B r‖≤‖B‖*Real.exp (-hgap*r) := by
  have hl := actual_band_clock_exp_decay γ b r A hγ hb hr hA hband
  have h0 := actual_band_clock_exp_decay γ b0 r A0 hγ hb0 hr hA0 hband0
  unfold flow flowZ
  rw [real_exp_flow H r,real_exp_flow H₀ r]
  calc
    _ ≤ ‖exp ((-r:ℝ) • H)‖*‖B.comp (exp ((-r:ℝ) • H₀))‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖exp ((-r:ℝ) • H)‖*(‖B‖*‖exp ((-r:ℝ) • H₀)‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ Real.exp (-r*clock γ b)*(‖B‖*Real.exp (-r*clock γ b0)) :=
      mul_le_mul hl (mul_le_mul_of_nonneg_left h0 (norm_nonneg _))
        (by positivity) (Real.exp_nonneg _)
    _ = _ := by
      rw [show Real.exp (-r*clock γ b)*(‖B‖*Real.exp (-r*clock γ b0)) =
        ‖B‖*(Real.exp (-r*clock γ b)*Real.exp (-r*clock γ b0)) by ring,← Real.exp_add]
      congr 1
      ring_nf

/-- Norm-integrability on the infinite positive-time auxiliary
Sylvester interval, from actual spectral-clock decay. -/
theorem actual_sylvester_flow_integrable (B : F →L[ℂ] E) :
    IntegrableOn (flow H H₀ B) (Ioi (0:ℝ)) := by
  have hp : 0<hgap := add_pos (clock_pos γ b hγ hb) (clock_pos γ b0 hγ hb0)
  have hdom : IntegrableOn (fun r : ℝ => ‖B‖*Real.exp (-hgap*r)) (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp) 0).const_mul _
  have hcont : Continuous (flow H H₀ B) := continuous_iff_continuousAt.mpr
    (fun r => (actual_flow_derivative H H₀ B r).continuousAt)
  apply hdom.mono' hcont.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact actual_sylvester_flow_decay γ b b0 A A0 hγ hb hb0 hA hA0 hband hband0 B r hr.le

theorem actual_sylvester_flow_limit (B : F →L[ℂ] E) :
    Tendsto (flow H H₀ B) atTop (𝓝 0) := by
  have hp : 0<hgap := add_pos (clock_pos γ b hγ hb) (clock_pos γ b0 hγ hb0)
  have he : Tendsto (fun r : ℝ => Real.exp (-hgap*r)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hp))
  have hB : Tendsto (fun r : ℝ => ‖B‖*Real.exp (-hgap*r)) atTop (𝓝 0) := by
    simpa only [mul_zero] using he.const_mul ‖B‖
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun r => norm_nonneg _)) _ hB
  filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
  exact actual_sylvester_flow_decay γ b b0 A A0 hγ hb hb0 hA hA0 hband hband0 B r hr

omit hγ hb hb0 hA hA0 hband hband0 in
noncomputable def solution (B : F →L[ℂ] E) : F →L[ℂ] E :=
  ∫ r in Ioi (0:ℝ), flow H H₀ B r

/-- The true Bochner integral solves the actual band Sylvester equation.
The derivative is integrated against Lebesgue measure, with the exact
zero norm at infinity and actual initial value. -/
theorem actual_integral_sylvester_solution (B : F →L[ℂ] E) :
    sylvester H H₀ (solution γ A A0 B)=B := by
  have hi := actual_sylvester_flow_integrable γ b b0 A A0 hγ hb hb0 hA hA0 hband hband0 B
  have hd : IntegrableOn (fun r => -(sylvester H H₀ (flow H H₀ B r))) (Ioi (0:ℝ)) :=
    ((sylvester H H₀).integrable_comp hi).neg
  have he := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a:=0) (fun r _ => actual_flow_derivative H H₀ B r) hd
    (actual_sylvester_flow_limit γ b b0 A A0 hγ hb hb0 hA hA0 hband hband0 B)
  rw [actual_flow_zero,zero_sub,integral_neg,(sylvester H H₀).integral_comp_comm hi] at he
  exact neg_injective he

/-- The homogeneous true Sylvester equation has no nonzero bounded
cross-band solution: its semigroup is constant by the exact derivative
and also tends to zero by the true spectral gap. -/
theorem actual_sylvester_unique_zero (B : F →L[ℂ] E)
    (hz : sylvester H H₀ B=0) : B=0 := by
  have hd : ∀ r : ℝ, HasDerivAt (flow H H₀ B) 0 r := by
    intro r
    have h := actual_flow_derivative H H₀ B r
    have hzero : sylvester H H₀ (flow H H₀ B r)=0 := by
      unfold flow
      rw [← actual_flow_commutes_sylvester,hz]
      simp [flowZ]
    rw [hzero,neg_zero] at h
    exact h
  have hconst : ∀ r : ℝ, flow H H₀ B r=B := by
    intro r
    calc
      flow H H₀ B r=flow H H₀ B 0 :=
        is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
          (fun x => (hd x).deriv) r 0
      _=B := actual_flow_zero H H₀ B
  have hlim := actual_sylvester_flow_limit γ b b0 A A0 hγ hb hb0 hA hA0 hband hband0 B
  have hB : Tendsto (flow H H₀ B) atTop (𝓝 B) := by
    rw [show flow H H₀ B=(fun _ : ℝ => B) from funext hconst]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hB hlim

/-- Original physical-clock intertwining defect on the two regular
negative bands, expressed exactly as the true Sylvester integral.
The source is the actual constraint difference multiplied by -2γ². -/
theorem actual_physical_clock_sylvester (J : F →L[ℂ] E) :
    (H).comp J-J.comp H₀ =
      solution γ A A0 ((-2*γ^2:ℝ) • (A.comp J-J.comp A0)) := by
  let B := (-2*γ^2:ℝ) • (A.comp J-J.comp A0)
  let D := (H).comp J-J.comp H₀
  have hD : sylvester H H₀ D=B := by
    unfold D B
    rw [actual_sylvester_algebra,← pow_two,← pow_two,
      actual_band_clock_square γ b A hγ hb hA hband,
      actual_band_clock_square γ b0 A0 hγ hb0 hA0 hband0]
    ext x
    simp [ContinuousLinearMap.comp_apply,smul_sub]
  have hS := actual_integral_sylvester_solution γ b b0 A A0 hγ hb hb0 hA hA0 hband hband0 B
  change D=solution γ A A0 B
  apply sub_eq_zero.mp
  apply actual_sylvester_unique_zero γ b b0 A A0 hγ hb hb0 hA hA0 hband hband0
  rw [map_sub,hD,hS,sub_self]

#print axioms actual_sylvester_flow_decay
#print axioms actual_sylvester_flow_integrable
#print axioms actual_integral_sylvester_solution
#print axioms actual_sylvester_unique_zero
#print axioms actual_physical_clock_sylvester
end LQG.Phenomenology.GowdyPhysicalClockSylvesterRepair

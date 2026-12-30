import LQG.SpinFoam.RepairHigherGreenDomain
import LQG.SpinFoam.RepairCompactChartWeighted
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Filter Real Set LightlikePort
open LQG.Kinematics.Graph LQG.Kinematics.Graph.Spin.PW
open LQG.SpinFoam.CompactCarrier LQG.SpinFoam.CompactChartMeasure
open scoped InnerProductSpace ComplexConjugate
noncomputable section
set_option maxHeartbeats 200000

def compactMagBound(n:ℕ)(k:MagIx n)(R:ℝ)(z:ℂ):ℝ:=
  Real.sqrt Real.pi*chartMagNorm n k*(1+‖z‖^2)/(Real.exp R+Real.exp (-R)*‖z‖^2)

lemma compactMagBound_nonneg(n:ℕ)(k:MagIx n)(R:ℝ)(z:ℂ):0≤compactMagBound n k R z:=by
  unfold compactMagBound chartMagNorm;positivity

lemma compactMagBound_cont(n:ℕ)(k:MagIx n)(R:ℝ):Continuous (compactMagBound n k R):=by
  unfold compactMagBound
  exact Continuous.div₀ (by fun_prop) (by fun_prop) (fun z=>by positivity)

lemma compact_weight_norm(n:ℕ)(p:ℝ)(g:SU2)(hg:g.val 0 0≠0):
    ‖liftWeight n p g‖=Real.sqrt Real.pi*(1+‖coord g‖^2):=by
  have h:=liftWeight_norm_sq n p g hg
  unfold densityReal at h
  rw [inv_inv] at h
  apply le_antisymm <;> apply le_of_sq_le_sq _ (by positivity)
  · rw [h,mul_pow,Real.sq_sqrt Real.pi_pos.le]
  · rw [h,mul_pow,Real.sq_sqrt Real.pi_pos.le]

lemma actual_compact_magnetic_pointwise(n:ℕ)(γ R:ℝ)(k:MagIx n):
    ∀ᵐg:SU2 ∂H,‖planeToCompact n (γ*((n:ℝ)/2)) (translatedMagnetic n γ (cartanFrame R) k) g‖
        ≤compactMagBound n k R (coord g):=by
  filter_upwards [planeToCompact_ae n (γ*((n:ℝ)/2)) (translatedMagnetic n γ (cartanFrame R) k),
    chart_quasiPreserving.ae_eq_comp (boostedMagRaw_ae n γ R k),chart_pole_null] with g hg hraw hpole
  simp only [Function.comp_apply] at hraw
  rw [hg,hraw,norm_mul,compact_weight_norm n _ g hpole]
  unfold compactMagBound
  calc
    _≤(Real.sqrt Real.pi*(1+‖coord g‖^2))*(chartMagNorm n k/(Real.exp R+Real.exp (-R)*‖coord g‖^2)):=
      mul_le_mul_of_nonneg_left (boostedMagRaw_full_bound n _ R k (coord g)) (by positivity)
    _=_:=by ring

lemma compactMagBound_integral(n:ℕ)(k:MagIx n)(R:ℝ)(hR:0<R):
    (∫g:SU2,compactMagBound n k R (coord g) ∂H)=
       Real.sqrt Real.pi*chartMagNorm n k*phiRadial R:=by
  have hmap:=integral_map (μ:=H) coord_measurable.aemeasurable
    (f:=compactMagBound n k R) (compactMagBound_cont n k R).stronglyMeasurable.aestronglyMeasurable
  rw [actual_chart_measurePreserving.map_eq,planeMeasure,
    integral_withDensity_eq_integral_toReal_smul density_measurable (Eventually.of_forall fun z=>by unfold density;exact ENNReal.ofReal_lt_top)] at hmap
  rw [←hmap]
  have h (z:ℂ):(density z).toReal • compactMagBound n k R z =
      (chartMagNorm n k/Real.sqrt Real.pi)*bareChartMass R z:=by
    unfold density densityReal compactMagBound bareChartMass
    rw [ENNReal.toReal_ofReal (by positivity),unitChartSize,cartanChartSize]
    simp only [smul_eq_mul]
    field_simp [Real.pi_pos.ne',Real.sqrt_pos.2 Real.pi_pos |>.ne']
    linear_combination chartMagNorm n k*(Real.sq_sqrt Real.pi_pos.le)
  simp_rw [h,integral_const_mul]
  rw [cartan_mass_nonzero hR.ne']
  unfold phiRadial
  field_simp [Real.sqrt_pos.2 Real.pi_pos |>.ne']
  linear_combination -(chartMagNorm n k)*(Real.sq_sqrt Real.pi_pos.le)

lemma compactMagBound_integrable(n:ℕ)(k:MagIx n)(R:ℝ):
    Integrable (fun g:SU2=>compactMagBound n k R (coord g)) H:=by
  have hc:0≤Real.sqrt Real.pi*chartMagNorm n k:=by unfold chartMagNorm;positivity
  apply (integrable_const (μ:=H) (Real.sqrt Real.pi*chartMagNorm n k*Real.exp |R|)).mono'
    ((compactMagBound_cont n k R).measurable.comp coord_measurable).aestronglyMeasurable
  apply Eventually.of_forall
  intro g
  change ‖compactMagBound n k R (coord g)‖ ≤ _
  rw [Real.norm_of_nonneg (compactMagBound_nonneg _ _ _ _)]
  unfold compactMagBound
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  apply (div_le_iff₀ (by positivity)).2
  have h1:1≤Real.exp (|R|)*Real.exp R:=by rw [←Real.exp_add];exact Real.one_le_exp (by linarith [neg_abs_le R])
  have h2:1≤Real.exp (|R|)*Real.exp (-R):=by rw [←Real.exp_add];exact Real.one_le_exp (by linarith [le_abs_self R])
  have h3:=mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖coord g‖)
  nlinarith only [h1,h3]

/-- Actual full compact carrier overlap bound for ANY continuous
test, not only K-finite polynomials. Thus the true Green form
is bounded in the compact uniform norm before the recurrence. -/
theorem actual_compact_green_overlap(n:ℕ)(γ R:ℝ)(hR:0<R)(k:MagIx n)(F:FunSpace):
    ‖⟪embedding F,planeToCompact n (γ*((n:ℝ)/2)) (translatedMagnetic n γ (cartanFrame R) k)⟫_ℂ‖≤
      ‖F‖*(Real.sqrt Real.pi*chartMagNorm n k*phiRadial R):=by
  let w:=planeToCompact n (γ*((n:ℝ)/2)) (translatedMagnetic n γ (cartanFrame R) k)
  have hI:Integrable (fun g:SU2=>‖F‖*compactMagBound n k R (coord g)) H:=
    (compactMagBound_integrable n k R).const_mul _
  have hE:∀ᵐg:SU2 ∂H,‖inner ℂ (embedding F g) (w g)‖≤‖F‖*compactMagBound n k R (coord g):=by
    filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) H F,actual_compact_magnetic_pointwise n γ R k] with g hg hw
    rw [hg]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul (ContinuousMap.norm_coe_le_norm F g) hw (by positivity) (norm_nonneg _))
  have he:Integrable (fun g:SU2=>inner ℂ (embedding F g) (w g)) H:=
    hI.mono' ((Lp.aestronglyMeasurable (embedding F)).inner (Lp.aestronglyMeasurable w)) hE
  rw [L2.inner_def]
  calc
    _≤∫g:SU2,‖inner ℂ (embedding F g) (w g)‖ ∂H:=norm_integral_le_integral_norm _
    _≤_:=by
      have h:=integral_mono_ae he.norm hI hE
      rw [integral_const_mul,compactMagBound_integral n k R hR] at h
      exact h
#print axioms actual_compact_green_overlap
end
end LQG.SpinFoam.Magnetic

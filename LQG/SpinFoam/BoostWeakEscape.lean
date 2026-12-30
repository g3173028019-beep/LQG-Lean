import LQG.SpinFoam.ScalarBoostLeakage
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Along an unbounded physical Cartan boost the scalar principal-series
orbit escapes *every fixed finite test family*, not only its lowest spin
line. This is pointwise control at group elements, not an error estimate
after integration of the four-simplex vertex. -/
namespace LQG.SpinFoam.Boost
open Complex MeasureTheory LightlikePort Filter Set
open scoped ComplexConjugate InnerProductSpace Topology ENNReal
noncomputable section

theorem moved_values (r:ℝ) : moved r=ᵐ[volume] fun z:ℂ=>((Real.exp r+Real.exp (-r)*‖z‖^2:ℝ):ℂ)⁻¹ := by
  have H:=vector_rotated_ae 0 0 (antipode eta) ((sizeSq_antipode _).trans eta_unit) (cartanFrame r)
  filter_upwards [H] with z hz
  change moved r z=cohWave 0 0 (antipode eta) (transport (cartanFrame r) (chart z)) at hz
  rw [hz]
  simp [cohWave,phaseWeight,cartanChartSize]

theorem sup_decay (r:ℝ) : ∀ᵐ z:ℂ,‖moved r z‖≤Real.exp (-r) := by
  filter_upwards [moved_values r] with z hz
  rw [hz,norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (le_add_of_nonneg_right (by positivity))

theorem l1_test_bound (f:L2C) (hi:Integrable (fun z:ℂ=>f z)) (r:ℝ) :
    ‖⟪f,moved r⟫_ℂ‖ ≤ (∫ z:ℂ,‖f z‖)*Real.exp (-r) := by
  rw [MeasureTheory.L2.inner_def,←integral_mul_const]
  apply norm_integral_le_of_norm_le (hi.norm.mul_const _)
  filter_upwards [sup_decay r] with z hz
  rw [RCLike.inner_apply,norm_mul,RCLike.norm_conj]
  nlinarith [mul_nonneg (norm_nonneg (f z)) (sub_nonneg.mpr hz)]

theorem l1_dense (f:L2C) {d:ℝ} (hd:0<d) :
    ∃ g:L2C,Integrable (fun x:ℂ=>g x) ∧ ‖f-g‖≤d := by
  let hf:=Lp.memLp f
  obtain ⟨g,hcomp,he,hcont,hg⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (ENNReal.ofReal_pos.mpr hd).ne'
  refine ⟨hg.toLp g,(hcont.integrable_of_hasCompactSupport hcomp).congr (MemLp.coeFn_toLp hg).symm,?_⟩
  calc
    ‖f-hg.toLp g‖=‖(hf.sub hg).toLp ((fun x=>f x)-g)‖ := by rw [MemLp.toLp_sub hf hg,Lp.toLp_coeFn f hf]
    _=(eLpNorm ((fun x=>f x)-g) 2 volume).toReal := Lp.norm_toLp .. 
    _≤(ENNReal.ofReal d).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
    _=d := ENNReal.toReal_ofReal hd.le

theorem weak_escape (f:L2C) : Tendsto (fun r:ℝ=>⟪f,moved r⟫_ℂ) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let d:=ε/(2*(‖seed‖+1))
  have hd : 0<d:=by dsimp [d];positivity
  obtain ⟨g,hgi,hgap⟩:=l1_dense f hd
  have err : d*‖seed‖<ε/2 := by dsimp [d];field_simp;linarith
  have small : Tendsto (fun r:ℝ=>(∫ z:ℂ,‖g z‖)*Real.exp (-r)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=∫ z:ℂ,‖g z‖)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [small.eventually_lt_const (half_pos hε)] with r hr
  rw [dist_zero_right]
  have HH := norm_add_le (⟪f-g,moved r⟫_ℂ) (⟪g,moved r⟫_ℂ)
  rw [inner_sub_left,sub_add_cancel] at HH
  have hf' := norm_inner_le_norm (𝕜:=ℂ) (f-g) (moved r)
  rw [moved_norm,inner_sub_left] at hf'
  linarith [l1_test_bound g hgi r,mul_le_mul_of_nonneg_right hgap (norm_nonneg seed)]

#print axioms moved_values
#print axioms weak_escape
end
end LQG.SpinFoam.Boost

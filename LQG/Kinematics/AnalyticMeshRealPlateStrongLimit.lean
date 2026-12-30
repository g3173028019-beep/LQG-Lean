import LQG.Kinematics.AnalyticMeshRealPlateFluctuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.PSeries
/-! A countable full-measure physical event on one macroscopic square.
All integer n×n refinements (not just a sparse subsequence) suffice.
Square-summability of the RMS, not independence across refinements,
drives the limit. The last formula is the squared strong-operator error
on any L² state or with any normal L¹ position density. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate
open Set MeasureTheory Filter
open scoped Topology
open LQG.Kinematics.AnalyticMesh.ManifoldReal
theorem fluct_sq_integrable (k:ℕ):Integrable (fun A=>(fluct k A)^2) law:=by
 refine (integrable_const (1:ℝ)).mono' ((fluct_meas k).pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall ?_)
 intro A;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
 have bd:=abs_le.mp (bounded k A);nlinarith [mul_nonneg (sub_nonneg.mpr bd.2) (show 0≤1+fluct k A by linarith [bd.1])]
theorem actual_limit:∀ᵐ A ∂law,Tendsto (fun k=>fluct k A) atTop (𝓝 0):=by
 let X:ℕ→(Arc Three→SU2)→ℝ≥0:=fun k A=>⟨(fluct k A)^2,sq_nonneg _⟩
 have conv (k:ℕ)(A):(X k A:ℝ≥0∞)=ENNReal.ofReal ((fluct k A)^2):=by
   change _=ENNReal.ofReal ((X k A:ℝ≥0):ℝ);simp
 have meas (k:ℕ):AEMeasurable (fun A=>(X k A:ℝ≥0∞)) law:=by
   simp_rw [conv];exact ((fluct_meas k).pow_const 2).ennreal_ofReal.aemeasurable
 have eq (k:ℕ):(∫⁻A,(X k A:ℝ≥0∞) ∂law)=ENNReal.ofReal (1/(4*(k+1:ℝ)^2)):=by
   simp_rw [conv];rw [←ofReal_integral_eq_lintegral_ofReal (fluct_sq_integrable k) (Filter.Eventually.of_forall (fun _=>sq_nonneg _)),fluct_ell2]
 have base:Summable (fun k:ℕ=>1/(k:ℝ)^2):=Real.summable_one_div_nat_pow.mpr (by norm_num)
 have shift:= (summable_nat_add_iff (f:=fun k:ℕ=>1/(k:ℝ)^2) 1).mpr base
 have summ:Summable (fun k:ℕ=>1/(4*(k+1:ℝ)^2)):= (shift.mul_left (1/4:ℝ)).congr (fun k=>by push_cast;ring)
 have finite:(∫⁻A,∑'k,(X k A:ℝ≥0∞) ∂law)≠∞:=by rw [lintegral_tsum meas];simp_rw [eq];exact summ.tsum_ofReal_ne_top
 filter_upwards [ae_lt_top' (AEMeasurable.tsum meas) finite] with A good
 have sm:Summable (fun n=>(X n A:ℝ)):=ENNReal.tsum_coe_ne_top_iff_summable_coe.mp good.ne
 have zero:Tendsto (fun k=>(fluct k A)^2) atTop (𝓝 0):=sm.tendsto_atTop_zero
 apply tendsto_zero_iff_norm_tendsto_zero.mpr
 simpa only [Function.comp_def,Real.sqrt_zero,Real.sqrt_sq_eq_abs,Real.norm_eq_abs] using (Real.continuous_sqrt.tendsto (0:ℝ)).comp zero
theorem defect_one:∀ᵐ A ∂law,Tendsto (fun k=>defect k A) atTop (𝓝 1):=by
 filter_upwards [actual_limit] with A h;simpa [defect] using (tendsto_const_nhds (x:=(1:ℝ))).sub h
theorem normal_density (ρ:(Arc Three→SU2)→ℝ)(int:Integrable ρ law):
 Tendsto (fun k=>∫A,(fluct k A)^2*ρ A ∂law) atTop (𝓝 0):=by
 have bd (k:ℕ)(A):‖(fluct k A)^2*ρ A‖≤‖ρ A‖:=by
   rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
   have z:=abs_le.mp (bounded k A)
   have h:(fluct k A)^2≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr z.2) (show 0≤1+fluct k A by linarith [z.1])]
   exact mul_le_of_le_one_left (norm_nonneg _) h
 have lim:∀ᵐ A ∂law,Tendsto (fun k=>(fluct k A)^2*ρ A) atTop (𝓝 ((fun _=>0) A)):=by
   filter_upwards [actual_limit] with A h;simpa using (h.pow 2).mul (tendsto_const_nhds (x:=ρ A))
 simpa using tendsto_integral_of_dominated_convergence (fun A=>‖ρ A‖)
   (fun k=>((fluct_meas k).pow_const 2).aestronglyMeasurable.mul int.aestronglyMeasurable) int.norm
   (fun k=>Filter.Eventually.of_forall (bd k)) lim
theorem vector_state (ψ:(Arc Three→SU2)→ℂ)(mem:MemLp ψ 2 law):
 Tendsto (fun k=>∫A,(fluct k A)^2*‖ψ A‖^2 ∂law) atTop (𝓝 0):=
 normal_density _ (by simpa using mem.integrable_norm_rpow')
#print axioms actual_limit
#print axioms vector_state
end LQG.Kinematics.Graph.ManifoldAL.Plate

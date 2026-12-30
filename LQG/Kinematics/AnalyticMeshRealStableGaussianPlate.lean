import LQG.Kinematics.AnalyticMeshRealGaussianHilbertPlate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Finite, complex L¹ densities on physical AL configurations. Every
normal state has the same Gaussian characteristic limit: finite graph
cylinders need not be dense pointwise and a multiplier need not
converge strongly. Truncation removes the bounded-density restriction. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Plate.Observed
open Set Filter MeasureTheory
open scoped Topology ComplexConjugate
open LQG.Kinematics.AnalyticMesh.ManifoldReal
def trunc (ρ:Dom→ℂ)(j:ℕ)(A:Dom):ℂ:=if ‖ρ A‖≤(j:ℝ) then ρ A else 0
theorem trunc_meas (ρ:Dom→ℂ)(m:Measurable ρ)(j:ℕ):Measurable (trunc ρ j):=
 m.ite (measurableSet_le m.norm measurable_const) measurable_const
theorem trunc_bound (ρ:Dom→ℂ)(j:ℕ)(A):‖trunc ρ j A‖≤(j:ℝ):=by unfold trunc;split <;> simp_all
theorem rest_bound (ρ:Dom→ℂ)(j:ℕ)(A):‖ρ A-trunc ρ j A‖≤‖ρ A‖:=by unfold trunc;split <;> simp_all
theorem tail (ρ:Dom→ℂ)(m:Measurable ρ)(i:Integrable ρ law):
 Tendsto (fun j=>∫A,‖ρ A-trunc ρ j A‖ ∂law) atTop (𝓝 0):=by
 have lim (A):Tendsto (fun j=>‖ρ A-trunc ρ j A‖) atTop (𝓝 0):=by
   obtain ⟨j,h⟩:=exists_nat_ge ‖ρ A‖
   apply tendsto_const_nhds.congr';filter_upwards [eventually_ge_atTop j] with k hk
   have b:‖ρ A‖≤(k:ℝ):=h.trans (by exact_mod_cast hk);simp [trunc,b]
 simpa using tendsto_integral_of_dominated_convergence (μ:=law) (fun A=>‖ρ A‖)
   (fun j=>(m.sub (trunc_meas ρ m j)).norm.aestronglyMeasurable) i.norm
   (fun j=>Eventually.of_forall (rest_bound ρ j)) (Eventually.of_forall lim)
theorem bounded_weight (t:ℝ)(k:ℕ)(ρ:Dom→ℂ)(i:Integrable ρ law):Integrable (fun A=>centeredWave t k A*ρ A) law:=
 (i.norm.const_mul (2:ℝ)).mono' ((centered_meas t k).aestronglyMeasurable.mul i.aestronglyMeasurable)
   (Eventually.of_forall (fun A=>by rw [norm_mul];exact mul_le_mul_of_nonneg_right (center_bound t k A) (norm_nonneg _)))
theorem abs_weight (t:ℝ)(k:ℕ)(ρ:Dom→ℂ)(i:Integrable ρ law):
 ‖∫A,centeredWave t k A*ρ A ∂law‖≤2*∫A,‖ρ A‖ ∂law:=by
 calc _≤∫A,‖centeredWave t k A*ρ A‖ ∂law:=norm_integral_le_integral_norm _
      _≤∫A,2*‖ρ A‖ ∂law:=integral_mono (bounded_weight t k ρ i).norm (i.norm.const_mul 2) (fun A=>by
          rw [norm_mul];exact mul_le_mul_of_nonneg_right (center_bound t k A) (norm_nonneg _))
      _=_:=integral_const_mul .. 
theorem all_weights_of_meas (t:ℝ)(ρ:Dom→ℂ)(m:Measurable ρ)(i:Integrable ρ law):
 Tendsto (fun k=>∫A,centeredWave t k A*ρ A ∂law) atTop (𝓝 0):=by
 apply Metric.tendsto_nhds.mpr;intro ε he
 obtain ⟨j,hj⟩:=((Metric.tendsto_nhds.mp (tail ρ m i) (ε/4) (by positivity))).exists
 rw [Real.dist_eq,sub_zero] at hj
 let Q:=trunc ρ j
 have mq:Measurable Q:=trunc_meas _ m _
 have iq:Integrable Q law:=(integrable_const (j:ℝ)).mono' mq.aestronglyMeasurable (Eventually.of_forall (trunc_bound _ _))
 have lp:MemLp (fun A=>conj (Q A)) 2 law:=MemLp.of_bound (Complex.continuous_conj.measurable.comp mq).aestronglyMeasurable
   (j:ℝ) (Eventually.of_forall (fun A=>by rw [Complex.norm_conj];exact trunc_bound _ _ _))
 have approx:=Metric.tendsto_nhds.mp (square_test t Q lp) (ε/2) (by positivity)
 filter_upwards [approx] with k near
 rw [dist_zero_right] at near ⊢
 have ir:Integrable (fun A=>ρ A-Q A) law:=i.sub iq
 have delta:=abs_weight t k (fun A=>ρ A-Q A) ir
 have split:(∫A,centeredWave t k A*ρ A ∂law)=
   (∫A,centeredWave t k A*Q A ∂law)+(∫A,centeredWave t k A*(ρ A-Q A) ∂law):=by
   rw [←integral_add (bounded_weight t k _ iq) (bounded_weight t k _ ir)]
   congr 1;funext A;ring
 rw [split]
 have less:(∫A,‖ρ A-Q A‖ ∂law)<ε/4:=(le_abs_self _).trans_lt hj
 exact (norm_add_le ..).trans_lt (by linarith [near,delta,less])
theorem all_weights (t:ℝ)(ρ:Dom→ℂ)(i:Integrable ρ law):
 Tendsto (fun k=>∫A,centeredWave t k A*ρ A ∂law) atTop (𝓝 0):=by
 let f:=i.aestronglyMeasurable.mk ρ;have eq:ρ=ᵐ[law]f:=i.aestronglyMeasurable.ae_eq_mk
 have hf:=all_weights_of_meas t f i.aestronglyMeasurable.stronglyMeasurable_mk.measurable (i.congr eq)
 apply hf.congr';apply Eventually.of_forall;intro k;apply integral_congr_ae
 filter_upwards [eq] with A h;rw [h]
def gaussian (t:ℝ):ℂ:=(Real.exp (-(t^2)/2):ℝ)
theorem stable_characteristic (t:ℝ)(ρ:Dom→ℂ)(i:Integrable ρ law):
 Tendsto (fun k=>∫A,wave t k A*ρ A ∂law) atTop (𝓝 (gaussian t*∫A,ρ A ∂law)):=by
 have g:Tendsto (mean t) atTop (𝓝 (gaussian t)):=Noise.constant_field t
 have h:= (all_weights t ρ i).add (g.mul (tendsto_const_nhds (x:=(∫A,ρ A ∂law))))
 have e (k):(∫A,centeredWave t k A*ρ A ∂law)+mean t k*(∫A,ρ A ∂law)=(∫A,wave t k A*ρ A ∂law):=by
   rw [←integral_const_mul,←integral_add (bounded_weight t k _ i) (i.const_mul _)]
   congr 1;funext A;unfold centeredWave;ring
 simpa only [e,zero_add] using h
#print axioms all_weights
#print axioms stable_characteristic
end LQG.Kinematics.Graph.ManifoldAL.Plate.Observed

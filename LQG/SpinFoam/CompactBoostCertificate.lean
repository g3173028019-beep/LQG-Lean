import LQG.SpinFoam.ScalarChartExpansion
import LQG.SpinFoam.FiniteShellNoUniform

/-! An explicit finite coherent subspace with uniform error on any
bounded |tanh r|≤q<1. The subspace uses powers of the magnetic-axis
spherical coordinate and requires at most N+1 modes; it is a proved
approximation for this chart scalar, not a full multi-link shell estimate. -/
namespace LQG.SpinFoam.Boost
open Complex MeasureTheory LightlikePort Filter Set Finset
open scoped BigOperators InnerProductSpace Topology
noncomputable section

def axisChart (k:ℕ) (z:ℂ):ℂ:=↑(weight0 z*(sky z)^k)
theorem axis_mem (k:ℕ) : MemLp (axisChart k) 2 volume := by
  apply (Lp.memLp (moved 0)).mono
  · unfold axisChart weight0 sky;fun_prop
  · filter_upwards [moved_values 0] with z hz
    simp only [hz,neg_zero,Real.exp_zero,one_mul,axisChart,norm_real,Real.norm_eq_abs,
      abs_mul,abs_of_pos (weight_pos _),abs_pow,norm_inv]
    rw [abs_of_pos (by positivity : 0<1+‖z‖^2)]
    exact mul_le_of_le_one_right (weight_pos z).le (pow_le_one₀ (abs_nonneg _) (sky_bound _))

def axisMode (k:ℕ):L2C := (axis_mem k).toLp _
def approx (r:ℝ) (N:ℕ):L2C := ∑ k∈range (N+1),(compactCoeff r k:ℂ) • axisMode k
def windowSpace (N:ℕ) : Submodule ℂ L2C := Submodule.span ℂ (Set.range (fun k:Fin (N+1)=>axisMode k))

instance window_finite (N:ℕ):FiniteDimensional ℂ (windowSpace N):=Module.Finite.span_of_finite _ (Set.finite_range _)
theorem window_rank (N:ℕ) : Module.finrank ℂ (windowSpace N)≤N+1 := by
  exact (finrank_range_le_card (R := ℂ) (fun k : Fin (N+1) => axisMode k.val)).trans_eq (Fintype.card_fin _)
theorem approximation_in_window (r:ℝ) (N:ℕ) : approx r N∈windowSpace N := by
  apply Submodule.sum_mem
  intro k h
  exact (windowSpace N).smul_mem _ (Submodule.subset_span ⟨⟨k,mem_range.mp h⟩,rfl⟩)

theorem approx_ae (r:ℝ) (N:ℕ) : approx r N=ᵐ[volume] fun z=> (chartPoly r N z:ℂ) := by
  have each (k:ℕ) : ((compactCoeff r k:ℂ) • axisMode k :L2C)=ᵐ[volume] fun z=>
      ((compactCoeff r k*(weight0 z*(sky z)^k):ℝ):ℂ) := by
    filter_upwards [Lp.coeFn_smul (compactCoeff r k:ℂ) (axisMode k),MemLp.coeFn_toLp (axis_mem k)] with z h1 h2
    change axisMode k z=axisChart k z at h2
    simpa only [Pi.smul_apply,smul_eq_mul,h2,axisChart,ofReal_mul] using h1
  filter_upwards [ae_all_iff.mpr each,Lp.coeFn_fun_finsetSum (range (N+1)) (fun k=>(compactCoeff r k:ℂ) • axisMode k)] with z he hs
  change approx r N z=∑ k∈range (N+1),((compactCoeff r k:ℂ) • axisMode k :L2C) z at hs
  rw [hs,chartPoly,ofReal_sum]
  exact Finset.sum_congr rfl (fun k _=>he k)

theorem chart_error (r:ℝ) (N:ℕ) :
    ‖moved r-approx r N‖ ≤ |Real.tanh r|^(N+1)*‖moved r‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (moved r) (approx r N),approx_ae r N,moved_values r] with z hs ha hm
  have hm' : moved r z=(radialWave r z:ℂ) := by simpa only [radialWave,ofReal_inv] using hm
  change (moved r-approx r N) z=moved r z-approx r N z at hs
  rw [hs,hm',ha,←ofReal_sub,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (radial_pos r z)]
  exact geometric_bound .. 

theorem uniform_certificate {q:ℝ} (hq:0≤q) (h1:q<1) {ε:ℝ} (hε:0<ε) :
    ∃ N:ℕ,∀ r:ℝ,|Real.tanh r|≤q → ∃ v∈windowSpace N, ‖moved r-v‖≤ε*‖moved r‖ := by
  have HT:=tendsto_pow_atTop_nhds_zero_of_lt_one hq h1
  obtain ⟨N,hN⟩:=eventually_atTop.mp (HT.eventually_lt_const hε)
  refine ⟨N,?_⟩
  intro r hr
  exact ⟨approx r N,approximation_in_window r N,(chart_error r N).trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ (abs_nonneg _) hr _).trans (hN (N+1) (by omega)).le) (norm_nonneg _))⟩

#print axioms window_rank
#print axioms chart_error
#print axioms uniform_certificate
end
end LQG.SpinFoam.Boost

import LQG.SpinFoam.FiniteSpinRadialFlux
import LQG.SpinFoam.PhysicalHaarReturn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The measurable radial polarisation response has a rigorously normalized
linear cutoff divergence at every n>0, versus cubic for spin zero. Cesàro
convergence here is a rescaling of Lebesgue intervals, not a numerical fit. -/
namespace LQG.SpinFoam.Magnetic
open MeasureTheory Set Finset Filter Real
open scoped Topology
noncomputable section

theorem radius_bound (γ:ℝ)(n:ℕ)(R:ℝ):radialReturn γ n R ≤ ((n:ℝ)+1)*sinh R^2:=by
  have H:(∑k∈Finset.range (n+1),‖magneticTransfer γ (R/2) n k‖^2) ≤ ∑_k∈Finset.range (n+1),(1:ℝ):=by
    apply sum_le_sum;intro k hk
    exact pow_le_one₀ (norm_nonneg _) (transfer_contracts γ _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
  simpa [radialReturn,mul_comm] using mul_le_mul_of_nonneg_left H (sq_nonneg (sinh R))

theorem finite_radius_uniform (γ:ℝ){n:ℕ}(hn:0<n):
    ∃ A:ℝ,∀ R,0 ≤ R→‖radialReturn γ n R‖ ≤ A:=by
  let c:ℝ:=2*((n:ℝ)+1)^2/((n:ℝ)^2*(1+γ^2))
  obtain ⟨S,hs⟩:=eventually_atTop.mp ((finite_spin_radial_limit γ hn).eventually_lt_const (show c<c+1 by linarith))
  let T:=max S 0
  refine ⟨max (c+1) (((n:ℝ)+1)*sinh T^2),?_⟩
  intro R hR
  rw [Real.norm_of_nonneg (by unfold radialReturn;positivity)]
  by_cases h:S ≤ R
  · exact (le_of_lt (hs R h)).trans (le_max_left _ _)
  · have s:sinh R ≤ sinh T:=sinh_le_sinh.mpr ((le_of_not_ge h).trans (le_max_left _ _))
    exact ((radius_bound γ n R).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sinh_nonneg_iff.mpr hR) s 2) (by positivity))).trans (le_max_right _ _)

theorem linear_cutoff (γ:ℝ){n:ℕ}(hn:0<n):
   Tendsto (fun T:ℝ=>(∫R in (0:ℝ)..T,radialReturn γ n R)/T) atTop
      (𝓝 (2*((n:ℝ)+1)^2/((n:ℝ)^2*(1+γ^2)))):=by
  let c:ℝ:=2*((n:ℝ)+1)^2/((n:ℝ)^2*(1+γ^2))
  obtain ⟨A,bound⟩:=finite_radius_uniform γ hn
  let f(T x:ℝ):=radialReturn γ n (x*T)
  let m:=volume.restrict (Ioc (0:ℝ) 1)
  have M(T:ℝ):AEStronglyMeasurable (f T) m:=((return_meas γ n).comp (measurable_id.mul_const T)).aestronglyMeasurable
  have B:∀ᶠ T:ℝ in atTop,∀ᵐ x ∂m,‖f T x‖ ≤ A:=by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact bound _ (mul_nonneg (mem_Ioc.mp hx).1.le hT)
  have point:∀ᵐ x ∂m,Tendsto (fun T:ℝ=>f T x) atTop (𝓝 c):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with x hx
    exact (finite_spin_radial_limit γ hn).comp (tendsto_id.const_mul_atTop (mem_Ioc.mp hx).1)
  have T:=tendsto_integral_filter_of_dominated_convergence (μ:=m) (fun _=>A) (Eventually.of_forall M) B (integrableOn_const (s:=Ioc (0:ℝ) 1) (C:=A)) point
  have C:(∫_x,c ∂m)=c:=by simp [m,measureReal_def]
  rw [C] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  change (∫x in Ioc (0:ℝ) 1,radialReturn γ n (x*t))=_
  rw [←intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_comp_mul_right _ ht.ne',zero_mul,one_mul,smul_eq_mul]
  ring
#print axioms linear_cutoff
end
end LQG.SpinFoam.Magnetic

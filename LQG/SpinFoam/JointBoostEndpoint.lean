import LQG.SpinFoam.FixedWeightLaplace
import LQG.SpinFoam.BoostMomentReduction

/-! Coupled high spin and arbitrarily large Cartan rapidity. The two
scales approach infinity along any sequences, with no prescribed rate
or double-scaling ansatz. Endpoint domination is independent of a=e^{-2R}. -/
namespace LQG.SpinFoam.Laplace
open Complex Filter MeasureTheory Set
open scoped Topology
noncomputable section

theorem variable_reduced_limit (γ:ℝ)(N:ℕ→ℕ)(a:ℕ→ℝ)(hN:Tendsto N atTop atTop)
  (ha:Tendsto a atTop (𝓝 0))(pos:∀i,0 ≤ a i){y:ℝ}(hy:0<y):
  Tendsto (fun i:ℕ=>reduced (a i) γ (N i) (y/(N i:ℝ))) atTop (𝓝 (Complex.exp (slope 0 γ*y))):=by
  have L₁:Tendsto (fun i:ℕ=>(N i:ℝ)*Real.log (1+y/(N i:ℝ))) atTop (𝓝 y):=by simpa [Function.comp_def] using (scaled_log 1 hy).comp hN
  have u:Tendsto (fun i:ℕ=>a i*y) atTop (𝓝 0):=by simpa using ha.mul_const y
  have L₂:Tendsto (fun i:ℕ=>(N i:ℝ)*Real.log (1+a i*(y/(N i:ℝ)))) atTop (𝓝 0):=by
    apply squeeze_zero' _ _ u
    · apply Eventually.of_forall;intro i
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_add_of_nonneg_right (mul_nonneg (pos i) (div_nonneg hy.le (Nat.cast_nonneg _)))))
    · filter_upwards [hN.eventually (eventually_gt_atTop (0:ℕ))] with i hi
      have hn:0<(N i:ℝ):=Nat.cast_pos.mpr hi
      have x:0 ≤ a i*(y/(N i:ℝ)):=mul_nonneg (pos i) (div_nonneg hy.le hn.le)
      have h:=mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (show 0<1+a i*(y/(N i:ℝ)) by linarith)) hn.le
      apply h.trans_eq;field_simp <;> ring
  have sumR:=((L₁.add L₂).neg.div_const 2)
  have difR:=((L₂.sub L₁).const_mul γ).div_const 2
  have sumC:=Complex.continuous_ofReal.continuousAt.tendsto.comp sumR
  have difC:=Complex.continuous_ofReal.continuousAt.tendsto.comp difR
  have P:Tendsto (fun i:ℕ=>(N i:ℂ)*phase (a i) γ (y/(N i:ℝ))) atTop (𝓝 (slope 0 γ*y)):=by
    convert sumC.add (difC.mul_const I) using 1
    · funext i;simp [phase];ring
    · simp [slope];ring
  have t0:Tendsto (fun i:ℕ=>y/(N i:ℝ)) atTop (𝓝 0):=tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN)
  have v:=(((t0.const_add (1:ℝ)).mul ((ha.mul t0).const_add 1)).inv₀ (by norm_num)).ofReal
  simpa only [reduced,amp,zero_mul,add_zero,one_mul,mul_one,inv_one,ofReal_one,Function.comp_def] using (Complex.continuous_exp.continuousAt.tendsto.comp P).mul v

theorem joint_weight_laplace (γ:ℝ)(k:ℕ)(N:ℕ→ℕ)(a:ℕ→ℝ)(hN:Tendsto N atTop atTop)
    (ha:Tendsto a atTop (𝓝 0))(pos:∀i,0<a i):
  Tendsto (fun i:ℕ=>(N i:ℂ)^(k+1)*∫t in Ioi (0:ℝ),(t:ℂ)^k*reduced (a i) γ (N i) t) atTop
    (𝓝 ((k.factorial:ℂ)/(-slope 0 γ)^(k+1))):=by
  let f(i:ℕ)(y:ℝ):ℂ:=(y:ℂ)^k*reduced (a i) γ (N i) (y/(N i:ℝ))
  have m(i:ℕ):Measurable (f i):=by unfold f reduced phase amp;fun_prop
  have b:∀ᶠ i:ℕ in atTop,∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),‖f i y‖ ≤ momentMajor k y:=by
    filter_upwards [hN.eventually (eventually_ge_atTop (2*(k+2)))] with i hi
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
    exact all_moment_major (pos i) γ k hi hy
  have p:∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),Tendsto (fun i=>f i y) atTop (𝓝 (expMoment (slope 0 γ) k y)):=by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
    exact (variable_reduced_limit γ N a hN ha (fun i=>(pos i).le) hy).const_mul ((y:ℂ)^k)
  have T:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ))) (momentMajor k)
    (Eventually.of_forall fun i=>(m i).aestronglyMeasurable) b (moment_major_integrable k) p
  rw [complex_laplace_moment (show (slope 0 γ).re < 0 by norm_num [slope])] at T
  apply T.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop (0:ℕ))] with i hi
  have hn:0<(N i:ℝ):=Nat.cast_pos.mpr hi;have nc:(N i:ℂ)≠0:=Nat.cast_ne_zero.mpr hi.ne'
  let W(t:ℝ):ℂ:=(t:ℂ)^k*reduced (a i) γ (N i) t
  have eq(y:ℝ):f i y=(N i:ℂ)^k*W (y*(N i:ℝ)⁻¹):=by
    simp only [f,W,div_eq_mul_inv,ofReal_mul,ofReal_inv,ofReal_natCast,mul_pow,inv_pow];field_simp
  simp_rw [eq,integral_const_mul]
  rw [integral_comp_mul_right_Ioi _ 0 (inv_pos.mpr hn),inv_inv,zero_mul,Complex.real_smul,ofReal_natCast,pow_succ];ring
#print axioms variable_reduced_limit
#print axioms joint_weight_laplace
end
end LQG.SpinFoam.Laplace

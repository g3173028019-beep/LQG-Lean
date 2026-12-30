import LQG.SpinFoam.WedgeLaplaceKernel

/-! Dominated convergence for the entire complex half-line integral, not
only quadratic Taylor data near its peak. -/
namespace LQG.SpinFoam.Laplace
open Complex Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

theorem halfLine_asymptotic {a:ℝ} (ha:0<a) (γ:ℝ) : Tendsto
    (fun n:ℕ=>(n:ℂ)*∫t in Ioi (0:ℝ),reduced a γ n t) atTop (𝓝 (-(slope a γ)⁻¹)) := by
  have meas(n:ℕ):AEStronglyMeasurable (fun y:ℝ=>reduced a γ n (y/n)) (volume.restrict (Ioi 0)) := by
    apply Measurable.aestronglyMeasurable;unfold reduced amp phase;fun_prop
  have bound : ∀ᶠ n:ℕ in atTop, ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),‖reduced a γ n (y/n)‖≤tailMajor y := by
    filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall (fun y hy=>reduced_major ha γ hn hy)
  have limit : ∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun n:ℕ=>reduced a γ n (y/n)) atTop
      (𝓝 (Complex.exp (slope a γ * y))) := by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall (fun y hy=>reduced_limit a γ hy)
  have H:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ))) tailMajor
    (Eventually.of_forall meas) bound major_integrable limit
  have neg : (slope a γ).re<0 := by simp [slope];linarith
  rw [integral_exp_mul_complex_Ioi neg 0] at H
  simp only [ofReal_zero,mul_zero,Complex.exp_zero,neg_div,one_div] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hn':0<(n:ℝ):=Nat.cast_pos.mpr hn
  simpa only [div_eq_mul_inv,mul_zero,inv_inv,Complex.real_smul,ofReal_natCast,zero_mul] using
    (integral_comp_mul_right_Ioi (reduced a γ n) 0 (inv_pos.mpr hn'))

#print axioms halfLine_asymptotic
end
end LQG.SpinFoam.Laplace

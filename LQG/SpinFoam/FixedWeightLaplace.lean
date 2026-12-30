import LQG.SpinFoam.MomentLaplaceBound
import LQG.SpinFoam.ComplexEndpointMoments

/-! The full, complex, k-th endpoint moment of the physical phase has an
exact Gamma/factorial limit on the whole half-line. Both the n-scaling
and the coefficient are proved, not fitted at finite spin or finite rapidity. -/
namespace LQG.SpinFoam.Laplace
open Complex MeasureTheory Filter Set
open scoped Topology
noncomputable section

theorem fixed_weight_laplace {a:ℝ}(ha:0<a)(γ:ℝ)(k:ℕ):
  Tendsto (fun n:ℕ=>(n:ℂ)^(k+1)*∫t in Ioi (0:ℝ),(t:ℂ)^k*reduced a γ n t) atTop
     (𝓝 ((k.factorial:ℂ)/(-(slope a γ))^(k+1))):=by
  let f(n:ℕ)(y:ℝ):ℂ:=(y:ℂ)^k*reduced a γ n (y/n)
  have meas(n:ℕ):AEStronglyMeasurable (f n) (volume.restrict (Ioi 0)):=by
    apply Measurable.aestronglyMeasurable;unfold f reduced amp phase;fun_prop
  have bound:∀ᶠ n:ℕ in atTop,∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),‖f n y‖ ≤ momentMajor k y:=by
    filter_upwards [eventually_ge_atTop (2*(k+2))] with n hn
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall (fun y hy=>all_moment_major ha γ k hn hy)
  have limit:∀ᵐ y ∂volume.restrict (Ioi (0:ℝ)),Tendsto (fun n=>f n y) atTop (𝓝 (expMoment (slope a γ) k y)):=by
    apply (ae_restrict_iff' measurableSet_Ioi).mpr
    exact Eventually.of_forall (fun y hy=>(reduced_limit a γ hy).const_mul ((y:ℂ)^k))
  have T:=tendsto_integral_filter_of_dominated_convergence (μ:=volume.restrict (Ioi (0:ℝ))) (momentMajor k)
    (Eventually.of_forall meas) bound (moment_major_integrable k) limit
  rw [complex_laplace_moment (show (slope a γ).re<0 by simp [slope];linarith)] at T
  apply T.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have nr:0<(n:ℝ):=Nat.cast_pos.mpr hn;have nc:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn.ne'
  let W(t:ℝ):ℂ:=(t:ℂ)^k*reduced a γ n t
  have sub(y:ℝ):f n y=(n:ℂ)^k*W (y*(n:ℝ)⁻¹):=by
    simp only [f,W,div_eq_mul_inv,ofReal_mul,ofReal_inv,ofReal_natCast,mul_pow,inv_pow];field_simp
  simp_rw [sub,integral_const_mul]
  rw [integral_comp_mul_right_Ioi _ 0 (inv_pos.mpr nr),inv_inv,zero_mul,Complex.real_smul,ofReal_natCast,pow_succ]
  ring

#print axioms fixed_weight_laplace
end
end LQG.SpinFoam.Laplace

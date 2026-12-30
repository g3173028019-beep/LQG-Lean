import LQG.SpinFoam.FiniteShellNoUniform

/-! No uniform-in-boost finite external K-shell for any coherent minimal
spin, not just spin zero. The modulus of every (n=2j,p) Lorentzian wave
is controlled by the *same actual scalar orbit* at every point. -/
namespace LQG.SpinFoam.Boost
open Complex MeasureTheory LightlikePort Filter
open scoped ComplexConjugate InnerProductSpace Topology
noncomputable section

def orbit (n:ℕ) (p:ℝ) (ξ:Spinor) (h:sizeSq ξ=1) (r:ℝ):L2C :=
  principalSeries (n:ℤ) p (mirrorFrame (cartanFrame r)) (coherentVector n p ξ h)

theorem orbit_norm (n:ℕ) (p:ℝ) (ξ:Spinor) (h:sizeSq ξ=1) (r:ℝ) :
    ‖orbit n p ξ h r‖^2=Real.pi/((n:ℝ)+1) := by
  rw [orbit,principalSeries_norm,coherentVector_normalization]

theorem pointwise_domination (n:ℕ) (p:ℝ) (ξ:Spinor) (h:sizeSq ξ=1) (r:ℝ) :
    ∀ᵐ z:ℂ, ‖orbit n p ξ h r z‖≤‖moved r z‖ := by
  filter_upwards [vector_rotated_ae n p ξ h (cartanFrame r),moved_values r] with z hz hv
  change orbit n p ξ h r z=_ at hz
  rw [hz,hv,norm_inv,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have H:=cohWave_estimate n p h (transport_ne_zero (cartanFrame r) (chart_ne z))
  rwa [cartanChartSize] at H

theorem modulus_mem (f:L2C) : MemLp (fun u:ℂ=>(‖f u‖:ℂ)) 2 volume := by
  apply (Lp.memLp f).mono
  · exact continuous_ofReal.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f).norm
  · exact Filter.Eventually.of_forall (fun u=>by simp)

def modulus (f:L2C):L2C:=(modulus_mem f).toLp _
theorem scalar_test_positive (f:L2C) (r:ℝ) :
    ‖⟪modulus f,moved r⟫_ℂ‖=∫ z:ℂ,‖⟪f z,moved r z⟫_ℂ‖ := by
  have H : ⟪modulus f,moved r⟫_ℂ=(↑(∫ z:ℂ,‖⟪f z,moved r z⟫_ℂ‖):ℂ) := by
    rw [MeasureTheory.L2.inner_def,←integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [moved_values r,MemLp.coeFn_toLp (modulus_mem f)] with z hv hm
    change modulus f z=↑‖f z‖ at hm
    let w:=Real.exp r+Real.exp (-r)*‖z‖^2
    have hw : 0<w:=by dsimp [w];positivity
    change moved r z=(w:ℂ)⁻¹ at hv
    simp only [hm,hv,RCLike.inner_apply,norm_mul,norm_inv,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hw,ofReal_mul,ofReal_inv,Complex.conj_ofReal]
  rw [H,norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>norm_nonneg _))]

theorem all_simple_weak (n:ℕ) (p:ℝ) (ξ:Spinor) (h:sizeSq ξ=1) (f:L2C) :
    Tendsto (fun r:ℝ=>⟪f,orbit n p ξ h r⟫_ℂ) atTop (𝓝 0) := by
  apply squeeze_zero_norm (a:=fun r=>‖⟪modulus f,moved r⟫_ℂ‖)
  · intro r
    rw [scalar_test_positive,MeasureTheory.L2.inner_def]
    apply norm_integral_le_of_norm_le ((MeasureTheory.L2.integrable_inner (𝕜:=ℂ) f (moved r)).norm)
    filter_upwards [pointwise_domination n p ξ h r] with z hz
    simp only [RCLike.inner_apply,norm_mul,RCLike.norm_conj]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  · simpa using (weak_escape (modulus f)).norm

theorem arbitrary_finite_shell_loss (n:ℕ) (p:ℝ) (ξ:Spinor) (h:sizeSq ξ=1) (S:Submodule ℂ L2C) [FiniteDimensional ℂ S] :
    Tendsto (fun r:ℝ=>‖orbit n p ξ h r-S.starProjection (orbit n p ξ h r)‖^2) atTop (𝓝 (Real.pi/((n:ℝ)+1))) := by
  let x:=orbit n p ξ h
  let b:=stdOrthonormalBasis ℂ S
  have hp : Tendsto (fun r:ℝ=>S.orthogonalProjectionOnto (x r)) atTop (𝓝 0) := by
    simp_rw [b.orthogonalProjectionOnto_apply_eq_sum]
    simpa [x] using tendsto_finsetSum Finset.univ (fun i _=>(all_simple_weak n p ξ h (b i:L2C)).smul_const (b i))
  have hres (r:ℝ) : ‖x r-S.starProjection (x r)‖^2=Real.pi/((n:ℝ)+1)-‖S.orthogonalProjectionOnto (x r)‖^2 := by
    have hsum:=S.starProjection_add_starProjection_orthogonal (x r)
    have he : x r-S.starProjection (x r)=Sᗮ.starProjection (x r) := by nth_rw 1 [←hsum];abel
    have H:=Submodule.norm_sq_eq_add_norm_sq_starProjection (x r) S
    rw [he];change ‖x r‖^2=‖S.orthogonalProjectionOnto (x r)‖^2+‖Sᗮ.starProjection (x r)‖^2 at H
    have hn:=orbit_norm n p ξ h r;change ‖x r‖^2=_ at hn;linarith
  change Tendsto (fun r:ℝ=>‖x r-S.starProjection (x r)‖^2) _ _
  simp_rw [hres]
  simpa using (tendsto_const_nhds (x:=Real.pi/((n:ℝ)+1))).sub (hp.norm.pow 2)

#print axioms pointwise_domination
#print axioms arbitrary_finite_shell_loss
end
end LQG.SpinFoam.Boost

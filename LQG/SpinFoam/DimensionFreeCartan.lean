import LQG.SpinFoam.SymmetricCartanKernel

/-! Uniform-in-spin full Cartan coherent matrix coefficient. The angular
projection is performed before applying the radial absolute bound, so this
does not incorrectly claim a uniform pointwise bound on the chart density. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Set
open scoped ComplexConjugate BigOperators
noncomputable section

theorem cap_simple {c t:ℝ}(hc:0 ≤ c)(ht:0 ≤ t)(n:ℕ): radialCap c n t ≤ ((1+t)^2)⁻¹:=by
  rw [cap_factor hc ht]
  have onep:1 ≤ (1+c*t/(1+t)^2)^(((n:ℝ)+2)/2) :=Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
  apply inv_anti₀ (by positivity)
  exact le_mul_of_one_le_right (sq_nonneg _) onep

theorem cap_nonneg {c t:ℝ}(hc:0 ≤ c)(ht:0 ≤ t)(n:ℕ):0 ≤ radialCap c n t:=by
  unfold radialCap;have h:=productSize_pos hc ht;positivity

private theorem identity_major : Integrable (fun z:ℂ=>((1+‖z‖^2)^2)⁻¹) :=by
  have h:Integrable (fun z:ℂ=>(1+‖z‖^2)^(-(4:ℝ)/2)):=integrable_rpow_neg_one_add_norm_sq (by norm_num)
  convert h using 1;ext z;rw [show -(4:ℝ)/2= -(2:ℝ) by norm_num,Real.rpow_neg (by positivity)];norm_num

theorem cap_integrable (c:ℝ)(hc:0 ≤ c)(n:ℕ):Integrable (fun z:ℂ=>radialCap c n (‖z‖^2)):=by
  apply identity_major.mono'
  · apply Measurable.aestronglyMeasurable; unfold radialCap productSize; fun_prop
  · exact Filter.Eventually.of_forall (fun z=>by rw [Real.norm_of_nonneg (cap_nonneg hc (sq_nonneg _) _)];exact cap_simple hc (sq_nonneg _) _)

theorem modes_integrable (γ r:ℝ)(n:ℕ) {k l:ℕ}(hk:k ≤ n)(hl:l ≤ n):Integrable (mode (weight γ r n) k l) :=by
  apply (cap_integrable _ (sep_nonneg r) n).mono'
  · apply Measurable.aestronglyMeasurable; unfold mode weight productSize length separation;fun_prop
  · apply Filter.Eventually.of_forall;intro z
    let s:=Real.sqrt (1+‖z‖^2)
    have sq:s^2=1+‖z‖^2:=Real.sq_sqrt (by positivity)
    have h0:0 ≤ s:=Real.sqrt_nonneg _
    have h1:1 ≤ s:=by nlinarith [sq_nonneg ‖z‖]
    have s1:‖z‖ ≤ s:=by nlinarith [norm_nonneg z]
    have powLe (d:ℕ)(hd:d ≤ n):‖z‖^d ≤ s^n:=(pow_le_pow_left₀ (norm_nonneg _) s1 _).trans (pow_le_pow_right₀ h1 hd)
    have prod:‖z‖^k*‖z‖^l ≤ (1+‖z‖^2)^n:=by
      rw [←sq,pow_right_comm,show (s^n)^2=s^n*s^n by ring];exact mul_le_mul (powLe _ hk) (powLe _ hl) (by positivity) (pow_nonneg h0 _)
    rw [←weight_cap γ r n (sq_nonneg _),mode,norm_mul,norm_mul,norm_pow,norm_pow,norm_conj,mul_assoc]
    exact mul_le_mul_of_nonneg_left prod (norm_nonneg _)

theorem symmetric_chart_bound (γ r:ℝ)(n:ℕ){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1):
    ‖∫z:ℂ,chartDensity γ n (cartanFrame (-r)) (cartanFrame r) ξ η z‖ ≤
      Real.pi*∫t in Ioi (0:ℝ),radialCap (separation r) n t :=by
  let a:=weightA r ξ;let b:=weightB r ξ;let c:=weightC r (antipode η);let d:=weightD r (antipode η)
  let F:=weight γ r n
  have polar:‖a*c‖+‖b*d‖ ≤ 1:=polarizations r hx ((sizeSq_antipode _).trans hy)
  simp_rw [symmetric_density]
  change ‖∫z:ℂ,F (‖z‖^2)*(a+b*conj z)^n*(c+d*z)^n‖ ≤ _
  rw [project_integral F a b c d n (fun k hk l hl=>modes_integrable γ r n hk hl),←complex_normSq_radial]
  have M:Integrable (fun z:ℂ=>radialCap (separation r) n (‖z‖^2)):=cap_integrable _ (sep_nonneg _) _
  have pt(z:ℂ):‖F (‖z‖^2)*diagonalPoly n a b c d (‖z‖^2)‖ ≤ radialCap (separation r) n (‖z‖^2):=by
    rw [norm_mul,←weight_cap γ r n (sq_nonneg _)];exact mul_le_mul_of_nonneg_left (diagonal_bound n _ _ _ _ polar (sq_nonneg _)) (norm_nonneg _)
  exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _=>norm_nonneg _) M (Filter.Eventually.of_forall pt))

theorem dimension_free_cartan (γ r:ℝ) {n:ℕ}(hn:2 ≤ n) (hr:0 < separation r) {ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1):
    ((n:ℝ)+1)*‖∫z:ℂ,chartDensity γ n (cartanFrame (-r)) (cartanFrame r) ξ η z‖ ≤
      16*Real.pi/separation r :=by
  have b:=(symmetric_chart_bound γ r n hx hy).trans (mul_le_mul_of_nonneg_left (integrated_cap hr hn) Real.pi_pos.le)
  apply (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (n:ℝ)+1)).trans
  have H:(n:ℝ)+1 ≤ (n:ℝ)+2:=by linarith
  apply (mul_le_mul_of_nonneg_right H (show 0 ≤ Real.pi*(16/(((n:ℝ)+2)*separation r)) by positivity)).trans_eq
  field_simp

#print axioms modes_integrable
#print axioms dimension_free_cartan
end
end LQG.SpinFoam.Magnetic

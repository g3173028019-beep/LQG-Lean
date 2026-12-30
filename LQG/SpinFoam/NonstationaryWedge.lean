import LQG.SpinFoam.MagneticOrbitGap
import LQG.SpinFoam.OffShellSuppression

/-! Exponential suppression after the true complex angular integration,
even for rays that attain the real action maximum but miss its phase
stationarity. Hypotheses here are stated in the singular-axis Cartan frame. -/
namespace LQG.SpinFoam.Magnetic
open Complex MeasureTheory Set Filter Finset LightlikePort
open scoped ComplexConjugate BigOperators
noncomputable section

theorem symmetric_pair (r:ℝ)(z:ℂ):pairMass (cartanFrame (-r)) (cartanFrame r) z=(productSize (separation r) (‖z‖^2))⁻¹ := by
  rw [pairMass,←frame_length_form,←frame_length_form,cartanChartSize,cartanChartSize]
  apply congrArg Inv.inv;exact lengths_mul _ _

theorem weight_abs (γ r:ℝ)(n:ℕ){t:ℝ}(ht:0 ≤ t):‖weight γ r n t‖=(productSize (separation r) t*(Real.sqrt (productSize (separation r) t))^n)⁻¹:=by
  have hp:=productSize_pos (sep_nonneg r) ht
  rw [weight,norm_div,norm_exp_ofReal_mul_I,norm_mul,norm_pow,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hp,abs_of_nonneg (Real.sqrt_nonneg _),one_div]

theorem nonaxial_suppression (r:ℝ)(hr:0 < separation r){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1)
    (front:‖weightA r ξ*weightC r (antipode η)‖ < 1) (back:‖weightB r ξ*weightD r (antipode η)‖ < 1):
    ∃ q:ℝ,0 ≤ q ∧ q < 1 ∧ ∀(γ:ℝ)(n:ℕ),
    ‖∫z:ℂ,chartDensity γ n (cartanFrame (-r)) (cartanFrame r) ξ η z‖ ≤ q^n*∫z:ℂ,pairMass (cartanFrame (-r)) (cartanFrame r) z :=by
  let a:=weightA r ξ;let b:=weightB r ξ;let c:=weightC r (antipode η);let d:=weightD r (antipode η)
  let A:=‖a*c‖;let B:=‖b*d‖
  have hA:0 ≤ A:=norm_nonneg _
  have hB:0 ≤ B:=norm_nonneg _
  have polar:A+B ≤ 1:=polarizations r hx ((sizeSq_antipode _).trans hy)
  obtain ⟨q,hq,q1,qt⟩:=compact_orbit_gap hr hA hB polar front back
  refine ⟨q,hq,q1,?_⟩
  intro γ n
  let F:=weight γ r n
  simp_rw [symmetric_density]
  change ‖∫z:ℂ,F (‖z‖^2)*(a+b*conj z)^n*(c+d*z)^n‖ ≤ _
  rw [project_integral F a b c d n (fun k hk l hl=>modes_integrable γ r n hk hl),←integral_const_mul]
  have pt(z:ℂ):‖F (‖z‖^2)*diagonalPoly n a b c d (‖z‖^2)‖ ≤ q^n*pairMass (cartanFrame (-r)) (cartanFrame r) z:=by
    let t:=‖z‖^2
    let P:=productSize (separation r) t
    have ht:0 ≤ t:=sq_nonneg _
    have hp:0 < P:=productSize_pos hr.le ht
    have hR:0 < Real.sqrt P:=Real.sqrt_pos.mpr hp
    have u:t/(1+t)∈Icc (0:ℝ) 1:=⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
    have H:=qt _ u
    rw [←quotient_form hr.le hA hB ht, div_le_iff₀ hR] at H
    have hnum:= (coherent_diagonal_refined n a b c d ht).trans (pow_le_pow_left₀ (sq_nonneg _) H n)
    rw [norm_mul,symmetric_pair]
    have w:‖F t‖=(P*(Real.sqrt P)^n)⁻¹:=weight_abs γ r n ht
    change ‖F t‖ * ‖diagonalPoly n a b c d t‖ ≤ q^n*P⁻¹
    apply (mul_le_mul_of_nonneg_left hnum (norm_nonneg _)).trans_eq
    rw [w,mul_pow];field_simp [hp.ne',hR.ne']
  exact (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _)
    ((frame_pair_integrable ..).const_mul (q^n)) (Eventually.of_forall pt))

#print axioms nonaxial_suppression
end
end LQG.SpinFoam.Magnetic

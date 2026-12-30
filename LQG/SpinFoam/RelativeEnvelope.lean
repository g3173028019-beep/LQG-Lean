import LQG.SpinFoam.FacePairIntegral
import LQG.SpinFoam.PortCartanHaar
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The positive envelope of the native coherent face integral is exactly the
radial spherical envelope of the relative SL₂(ℂ) frame, no restriction on the
polarizations, frames, spin, or sign of γ. -/
namespace LQG.SpinFoam
open Complex Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section

theorem separation_relative (X Y : Frame) :
    (fromFrame X).crossTerm (fromFrame Y) = 2*LightlikePort.coshDist (X⁻¹*Y) := by
  change _ = 2*((‖(X⁻¹*Y).val 0 0‖^2+‖(X⁻¹*Y).val 0 1‖^2+
    ‖(X⁻¹*Y).val 1 0‖^2+‖(X⁻¹*Y).val 1 1‖^2)/2)
  have hm : (X⁻¹*Y).val = X.val.adjugate * Y.val := rfl
  rw [hm,Matrix.adjugate_fin_two]
  simp only [Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,Complex.sq_norm,
    fromFrame,HermForm.crossTerm,normSq_apply,conj_re,conj_im,mul_re,mul_im,
    add_re,add_im,neg_re,neg_im]
  ring

theorem separation_cartan (r : ℝ) :
    (fromFrame 1).crossTerm (fromFrame (cartanFrame r)) = 2*Real.cosh r := by
  rw [separation_relative,inv_one,one_mul]
  have h (s : ℝ) : (Real.exp (s/2))^2 = Real.exp s := by rw [sq,← Real.exp_add];ring_nf
  simp [-Complex.ofReal_exp,LightlikePort.coshDist,cartanFrame,Complex.norm_real,abs_of_pos
    (Real.exp_pos _),←neg_div,h,Real.cosh_eq]

/-- r/ sinh(r), extended to 1 at r=0, with input cosh(r). -/
def sphericalBound (x : ℝ) : ℝ :=
  let r := Real.arcosh x
  if r=0 then 1 else r/Real.sinh r

theorem coshDist_at_least_one (g : Frame) : 1 ≤ LightlikePort.coshDist g := by
  have h := frame_separation_ge 1 g
  rw [separation_relative,inv_one,one_mul] at h
  linarith

theorem frame_pair_radial_mass (X Y : Frame) :
    (∫ u, pairMass X Y u) = Real.pi * sphericalBound (LightlikePort.coshDist (X⁻¹*Y)) := by
  let x := LightlikePort.coshDist (X⁻¹*Y)
  let r := Real.arcosh x
  have hc : Real.cosh r = x := Real.cosh_arcosh (coshDist_at_least_one _)
  have he : (fromFrame X).crossTerm (fromFrame Y)=(fromFrame 1).crossTerm (fromFrame (cartanFrame r)) := by
    rw [separation_relative,separation_cartan,hc]
  rw [frame_mass_eq_of_separation he]
  have b (u : ℂ) : pairMass 1 (cartanFrame r) u = bareChartMass r u := by
    simp only [pairMass,bareChartMass,frame_length_form]
  simp_rw [b]
  change (∫ u, bareChartMass r u) = Real.pi*(if r=0 then 1 else r/Real.sinh r)
  split_ifs with e
  · rw [e,cartan_mass_zero,mul_one]
  · exact cartan_mass_nonzero e

theorem frame_pair_integrable (X Y : Frame) : Integrable (pairMass X Y) := by
  apply Integrable.of_integral_ne_zero
  rw [frame_pair_radial_mass]
  apply mul_ne_zero Real.pi_ne_zero
  simp only [sphericalBound]
  split_ifs with h
  · exact one_ne_zero
  · exact div_ne_zero h (fun hs => h (Real.sinh_eq_zero.mp hs))

theorem general_edge_envelope (γ : ℝ) (n : ℕ) (X Y : Frame) {xi eta : Spinor}
    (hx : sizeSq xi = 1) (hy : sizeSq eta = 1) :
    ‖∫ u : ℂ, chartDensity γ n X Y xi eta u‖ ≤
      Real.pi * sphericalBound (LightlikePort.coshDist (X⁻¹*Y)) := by
  rw [← frame_pair_radial_mass]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono ((propagator_absolutely_integrable γ _ _ _ hx hy).norm)
      (frame_pair_integrable _ _) (fun u => ?_))
  have hK : ‖eprlIntegrand γ n X Y (chart u) xi eta‖ ≤ 1 := by
    apply (sq_le_one_iff₀ (norm_nonneg _)).mp
    rw [← normSq_eq_norm_sq,eprlIntegrand_normSq]
    exact pow_le_one₀ (mul_nonneg (projection_nonneg ..) (projection_nonneg ..))
      (wedgeRatio_le_one (transport_ne_zero _ (chart_ne _))
        (transport_ne_zero _ (chart_ne _)) hx hy)
  unfold chartDensity pairMass
  rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_nonneg
    (mul_nonneg (sizeSq_nonneg _) (sizeSq_nonneg _)),← one_div,← frame_length_form,← frame_length_form]
  exact div_le_div_of_nonneg_right hK (mul_nonneg (sizeSq_nonneg _) (sizeSq_nonneg _))

#print axioms separation_relative
#print axioms frame_pair_radial_mass
#print axioms general_edge_envelope
end
end LQG.SpinFoam

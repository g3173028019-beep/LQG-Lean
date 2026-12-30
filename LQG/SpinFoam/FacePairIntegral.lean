import LQG.SpinFoam.FacePairInvariant
import LQG.SpinFoam.CartanPropagator
import Mathlib.MeasureTheory.Integral.Prod

/-! The projective propagator's positive envelope for *any* two determinant-one
Lorentz frames. A positive Feynman parameter separates the spinor integral into
inverse-square Hermitian factors; Tonelli/Fubini turns the full pair into a
single integral depending only on the Lorentz separation. -/
namespace LQG.SpinFoam
open MeasureTheory Set Complex
noncomputable section

def pairMass (X Y : Frame) (u : ℂ) : ℝ :=
  ((fromFrame X).chartQ u * (fromFrame Y).chartQ u)⁻¹

private theorem frame_chart_positive (X : Frame) (u : ℂ) : 0 < (fromFrame X).chartQ u := by
  rw [← frame_length_form]
  exact sizeSq_pos (transport_ne_zero X (chart_ne _))

theorem arbitrary_frame_mass_parameter (X Y : Frame) :
    (∫ u : ℂ, pairMass X Y u) =
      ∫ t in (0:ℝ)..1, Real.pi/(1+t*(1-t)*((fromFrame X).crossTerm (fromFrame Y)-2)) := by
  let M := fun t => (fromFrame X).mix (fromFrame Y) t
  let f := fun (t : ℝ) (z : ℂ) => (((M t).chartQ z)^2)⁻¹
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  have form (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      (∫ z, f t z) = Real.pi/(M t).det := by
    have p := frame_mixed_pos X Y (show t∈Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩)
    exact hermitian_chart_mass _ p.1 (lt_of_lt_of_le zero_lt_one p.2)
  have meas : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f M HermForm.chartQ HermForm.mix
    fun_prop
  have normf (t : ℝ) (z : ℂ) : ‖f t z‖ = f t z :=
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))
  have hi : Integrable (Function.uncurry f) (ν.prod volume) := by
    apply (integrable_prod_iff meas.aestronglyMeasurable).2
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      apply Integrable.of_integral_ne_zero
      change (∫ z, f t z) ≠ 0
      rw [form t ht]
      have p := (frame_mixed_pos X Y (show t∈Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩)).2
      exact (div_pos Real.pi_pos (lt_of_lt_of_le zero_lt_one p)).ne'
    · have hn : Integrable (fun _ : ℝ => Real.pi) ν :=
        integrableOn_const (measure_Ioc_lt_top.ne)
      apply hn.mono' (meas.aestronglyMeasurable.norm.integral_prod_right')
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      change ‖∫ z, ‖f t z‖‖ ≤ Real.pi
      simp_rw [normf]
      rw [form t ht]
      have p := (frame_mixed_pos X Y (show t∈Icc (0:ℝ) 1 from ⟨ht.1.le,ht.2⟩)).2
      have pd : 0 < (M t).det := lt_of_lt_of_le zero_lt_one p
      rw [Real.norm_of_nonneg (div_nonneg Real.pi_pos.le pd.le)]
      exact div_le_self Real.pi_pos.le p
  have swap := integral_integral_swap hi
  have it (u : ℂ) : (∫ t, f t u ∂ν) = pairMass X Y u := by
    change (∫ t in Ioc (0:ℝ) 1, f t u) = _
    rw [← intervalIntegral.integral_of_le zero_le_one]
    simp only [f,M,mixed_chart_value,pairMass]
    exact inverse_pair_parameter (frame_chart_positive _ _) (frame_chart_positive _ _)
  simp_rw [it] at swap
  rw [← swap,intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  change (∫ z, f t z) = Real.pi/_
  rw [form t ht,show (M t).det = _ from frame_mixed_det X Y t]

theorem frame_mass_eq_of_separation {X Y X' Y' : Frame}
    (h : (fromFrame X).crossTerm (fromFrame Y) = (fromFrame X').crossTerm (fromFrame Y')) :
    (∫ u, pairMass X Y u) = ∫ u, pairMass X' Y' u := by
  rw [arbitrary_frame_mass_parameter, arbitrary_frame_mass_parameter, h]

#print axioms arbitrary_frame_mass_parameter
#print axioms frame_mass_eq_of_separation
end
end LQG.SpinFoam

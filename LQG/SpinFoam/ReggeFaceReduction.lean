import LQG.SpinFoam.SingularFaceFrame
import LQG.SpinFoam.AlignedWedgeAsymptotic

/-! Exact coherent CP¹ integral at an arbitrary pair of frames with singular
incident rays. Compact endpoint basis changes and the common Lorentz gauge
are performed on the true measure; the residual U(1) phase is not discarded. -/
namespace LQG.SpinFoam.Laplace
open Complex Real Set Filter MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section

def signedBoost (s:ℂ):ℝ:=Real.log (normSq s)
def axialTwist(s:ℂ):ℂ:=conj s/(‖s‖:ℝ)
theorem twist_unit {s:ℂ} (hs:s≠0):‖axialTwist s‖=1 := by simp [axialTwist,norm_div,hs]
theorem rapidity_magnitude {s:ℂ} (hs:s≠0):Real.exp (signedBoost s/2)=‖s‖ := by
  unfold signedBoost
  rw [normSq_eq_norm_sq,Real.log_pow];push_cast;rw [show (2:ℝ)*Real.log ‖s‖/2=Real.log ‖s‖ by ring]
  exact Real.exp_log (norm_pos_iff.mpr hs)

theorem diag_cartan_length {s:ℂ} (hs:s≠0) (z:ℂ):
    sizeSq (transport (diagonal s hs) (chart z))=sizeSq (transport (cartanFrame (signedBoost s)) (chart z)) := by
  rw [cartanChartSize,signedBoost,Real.exp_neg,Real.exp_log (normSq_pos.mpr hs)]
  simp [diagonal,transport,chart,sizeSq,←normSq_eq_norm_sq]

theorem axis_twist_density (γ:ℝ) (n:ℕ) {s:ℂ} (hs:s≠0) (z:ℂ) :
    chartDensity γ n 1 (diagonal s hs) north south z=
      axialTwist s^n*chartDensity γ n 1 (cartanFrame (signedBoost s)) north south z := by
  have leftnum : herm (transport 1 (chart z)) north*herm (antipode south) (transport (diagonal s hs) (chart z))=conj s := by
    simp [herm,transport,chart,north,south,diagonal,antipode]
  have rightnum : herm (transport 1 (chart z)) north*herm (antipode south) (transport (cartanFrame (signedBoost s)) (chart z))=↑‖s‖ := by
    simp [-Complex.ofReal_exp,herm,transport,chart,north,south,cartanFrame,antipode,rapidity_magnitude hs]
  have angular_twist : angular (transport 1 (chart z)) (transport (diagonal s hs) (chart z)) north south=
        axialTwist s*angular (transport 1 (chart z)) (transport (cartanFrame (signedBoost s)) (chart z)) north south := by
    simp only [angular,leftnum,rightnum,diag_cartan_length hs];unfold axialTwist
    have hn : (↑‖s‖:ℂ)≠0:=ofReal_ne_zero.mpr (norm_pos_iff.mpr hs).ne'
    field_simp
  simp only [chartDensity,eprlIntegrand,coherentKernel,diag_cartan_length hs,angular_twist,mul_pow];ring

theorem axes_change (γ:ℝ) (n:ℕ) (X Y:Frame) {ξ η:Spinor} (hx:sizeSq ξ=1) (hy:sizeSq η=1) (z:ℂ):
    chartDensity γ n X Y ξ η z=chartDensity γ n (X*unitAxes ξ hx)
        (Y*unitAxes (antipode η) ((sizeSq_antipode _).trans hy)) north south z := by
  have hs : antipode south=north := by simp [south,north,antipode]
  have front(w:Spinor):herm (transport (unitAxes ξ hx) w) north=herm w ξ := by
    rw [herm_swap (transport _ _) north,herm_adjoint_transport,axes_north,←herm_swap]
  simp only [chartDensity,eprlIntegrand,coherentKernel,angular,hs,transport_mul_frame,axes_length,
    front,herm_adjoint_transport,axes_north]

theorem physical_face_reduction (γ:ℝ) (n:ℕ) (X Y:Frame) {ξ η:Spinor}
    (hξ:sizeSq ξ=1) (hη:sizeSq η=1) {s:ℂ} (hs:s≠0)
    (hg:act (X⁻¹*Y).val (antipode η)=scale s ξ) (ht:transport (X⁻¹*Y) ξ=scale (conj s) (antipode η)) :
    (∫z:ℂ,chartDensity γ n X Y ξ η z)=(axialTwist s)^n*axisProp γ (signedBoost s) n := by
  simp_rw [axes_change γ n X Y hξ hη]
  rw [coherent_face_relative _ _ _ _ _ _ (by simp [north,sizeSq]) (by simp [south,sizeSq])]
  have eq :=diagonal_for_pair (X⁻¹*Y) hξ ((sizeSq_antipode _).trans hη) hs hg ht
  rw [mul_inv_rev,←mul_assoc,show (unitAxes ξ hξ)⁻¹*X⁻¹*Y=(unitAxes ξ hξ)⁻¹*(X⁻¹*Y) by group,eq]
  simp_rw [axis_twist_density];rw [integral_const_mul];rfl

#print axioms axis_twist_density
#print axioms physical_face_reduction
end
end LQG.SpinFoam.Laplace

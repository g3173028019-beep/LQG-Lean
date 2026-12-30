import LQG.Continuum.HanAbsoluteNormalization
/-! The actual source model is absolutely integrable at every admissible
finite cutoff and positive fugacity (not just in the narrow high-cutoff
condensation band). This uses genuine unbounded seven-frame joint Haar and
the exact polar equivalence, not seven independent face integrations. -/
noncomputable section
open Finset MeasureTheory
open scoped ENNReal
namespace LQG.Continuum.HanPolar
open CubeStar BoostRadial LQG.SpinFoam.LightlikePort
variable {V:Type*}[Fintype V][AddCommGroup V]
theorem inverse_list {δ:Axis→V}{v:V}{d:Plane}(X:CubeStar.Field V):
 (rawList δ v d X).map kernel=(loopFrames δ v d X).map kernel:=by
  simp only [rawList,loopFrames,List.map_ofFn,Function.comp_def,unrotated,kernel_inv]
theorem oriented_absolute_bound (δ:Axis→V){A:ℕ}(ha:3≤A){l:ℝ}(hl:0<l)(g:ℝ)(X:CubeStar.Field V):
 ‖fullModel δ A l g X‖ₑ≤∏v:V,star kernel (X v):=by
  unfold fullModel microModel;simp_rw [full_local]
  rw [norm_prodE];simp_rw [norm_prodE]
  calc _≤∏v:V,∏d:Plane,((loopFrames δ v d X).map kernel).prod:=by
         apply Finset.prod_le_prod;intro v _;apply Finset.prod_le_prod;intro d _
         rw [←inverse_list,←major_as_edges,←ofReal_norm]
         exact ENNReal.ofReal_le_ofReal (face_majorized A ha l (-g) hl _)
       _=_:=by simp_rw [corner_product];exact periodic_cover δ (fun v e=>edgeValue kernel (pin (X v)) e)
theorem source_mass_finite (δ:Axis→V){A:ℕ}(ha:3≤A){l:ℝ}(hl:0<l)(g:ℝ):
 (∫⁻p,‖model δ A l g p‖ₑ ∂originalMeasure V)<⊤:=by
  rw [←microscopic_polar δ A l g (f:=fun z:ℂ=>‖z‖ₑ) measurable_enorm]
  apply (lintegral_mono (oriented_absolute_bound δ ha hl g)).trans_lt
  unfold siteMeasure;rw [repeated_sites starHaar (star kernel) star_meas]
  exact ENNReal.pow_lt_top finite_seven_frames
theorem arbitrary_source_integrable (δ:Axis→V){A:ℕ}(ha:3≤A){l:ℝ}(hl:0<l)(g:ℝ):
 Integrable (model δ A l g) (originalMeasure V):=⟨(model_meas δ A l g).aestronglyMeasurable,source_mass_finite δ ha hl g⟩
theorem positive_finite_normalizer (δ:Axis→V){A:ℕ}(ha:3≤A){l:ℝ}(hl:0<l)(g:ℝ):
 0<(∫⁻p,‖model δ A l g p‖ₑ ∂originalMeasure V) ∧ (∫⁻p,‖model δ A l g p‖ₑ ∂originalMeasure V)<⊤:=
 ⟨actual_absolute_pos δ ha hl g,source_mass_finite δ ha hl g⟩
#print axioms arbitrary_source_integrable
#print axioms positive_finite_normalizer
end LQG.Continuum.HanPolar

import LQG.SpinFoam.ProjectiveBochnerAtlas
import LQG.SpinFoam.AffineProjectiveDirections
import LQG.SpinFoam.RelativeEnvelope

/-! The other genuine projective chart is related to the first by one
fixed compact Lorentz rotation at both ends. Its exact max-entry frame
norm, two-column discrepancy and radial mass are unchanged. Hence one
affine parametrix, not unrelated local chart constants, covers the
entire physical coherent propagator. -/
namespace LQG.SpinFoam.AngularTriangle.Projective.Resolved
open MeasureTheory Complex Matrix GroupHessian LightlikePort Set
noncomputable section
def flipFrame:Frame:=SL2C.mk 0 (-1) 1 0 (by norm_num)
theorem flip_transport(u:ℂ):transport flipFrame (chart u)=southern u:=by simp [transport,chart,flipFrame,southern]
theorem flip_row0 (X:Frame)(j:Fin 2):(flipFrame*X).val 0 j= -(X.val 1 j):=by simp [flipFrame,Matrix.SpecialLinearGroup.coe_mul,mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
theorem flip_row1 (X:Frame)(j:Fin 2):(flipFrame*X).val 1 j=X.val 0 j:=by simp [flipFrame,Matrix.SpecialLinearGroup.coe_mul,mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two]
theorem flip_norm(X:Frame):‖entries (flipFrame*X)‖=‖entries X‖:=by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr;intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr;intro j
    fin_cases i
    · simpa [entries,flip_row0] using entry_bound X 1 j
    · simpa [entries,flip_row1] using entry_bound X 0 j
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr;intro i
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr;intro j
    fin_cases i
    · simpa [entries,flip_row1] using entry_bound (flipFrame*X) 1 j
    · simpa [entries,flip_row0] using entry_bound (flipFrame*X) 0 j
theorem flip_area(a b:Spinor):areaDet (act flipFrame.val a) (act flipFrame.val b)=areaDet a b:=by
  simp [areaDet,act,flipFrame];ring
def columnMis(X Y:Frame)(ξ χ:Spinor):ℝ:=discrepancy ξ χ (make X Y (chart 0))
theorem mis_draw(X Y:Frame)(ξ χ z:Spinor):discrepancy ξ χ (make X Y z)=columnMis X Y ξ χ:=rfl
theorem flip_mis(X Y:Frame)(ξ χ:Spinor):columnMis (flipFrame*X) (flipFrame*Y) ξ χ=columnMis X Y ξ χ:=by
  change ‖areaDet (act (N (flipFrame*X)) ξ) (act (N (flipFrame*Y)) χ)‖+‖areaDet (act (N (flipFrame*X)) (antipode ξ)) (act (N (flipFrame*Y)) (antipode χ))‖= _
  simp only [normalized_action,flip_norm,act_mul_frame,area_scale,flip_area]
  change _=‖areaDet (act (N X) ξ) (act (N Y) χ)‖+‖areaDet (act (N X) (antipode ξ)) (act (N Y) (antipode χ))‖
  simp only [normalized_action,area_scale]
def integrand(n m:ℕ)(p:ℝ)(X Y:Frame)(ξ η z:Spinor):ℂ:=field n p X Y ξ η z ^m*(invFaceDensity X Y z:ℂ)
theorem integrand_hom(n m:ℕ)(p:ℝ)(X Y:Frame)(ξ η z:Spinor){c:ℂ}(nc:c≠0):
    integrand n m p X Y ξ η (scale c z)=((‖c‖^4)⁻¹:ℝ) • integrand n m p X Y ξ η z:=by
  simp only [integrand,field_scale _ _ _ _ _ _ _ nc,invFace_homogeneous,Complex.real_smul,ofReal_mul];ring
theorem south_north(n m:ℕ)(p:ℝ)(X Y:Frame)(ξ η:Spinor)(v:ℂ):
    integrand n m p X Y ξ η (southern v)=integrand n m p (flipFrame*X) (flipFrame*Y) ξ η (chart v):=by
  simp only [integrand,invFaceDensity,field,faceK,transport_mul_frame,flip_transport]
theorem full_chart_envelope(n m:ℕ)(p:ℝ)(X Y:Frame){ξ η:Spinor}(ux:sizeSq ξ=1)(uy:sizeSq η=1)(u:ℂ):
    ‖integrand n m p X Y ξ η (chart u)‖≤pairMass X Y u:=by
  have non : (0:ℝ) ≤ invFaceDensity X Y (chart u):=(invFace_pos _ _ (chart_ne _)).le
  have iden:invFaceDensity X Y (chart u)=pairMass X Y u:=by rw [pairMass,←frame_length_form,←frame_length_form];rfl
  change ‖faceK _ _ _ _ _ _ _ ^ m*(_ :ℂ)‖≤_
  rw [norm_mul,norm_pow,face_norm n p X Y (chart_ne _) ξ η,Complex.norm_real,Real.norm_of_nonneg non,←iden]
  exact mul_le_of_le_one_left non (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) (Qle X Y (chart_ne u) ux uy)))
#print axioms flip_mis
#print axioms full_chart_envelope
end
end LQG.SpinFoam.AngularTriangle.Projective.Resolved

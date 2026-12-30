import LQG.SpinFoam.OffShellSuppression
import LQG.SpinFoam.SingularFaceFrame

/-! The matching locus for one moving endpoint has zero *physical* SL₂(C)
Haar measure. In the Bruhat chart the unsubtracted bad set is a complex
hyperplane, not an informal codimension count. -/
namespace LQG.SpinFoam.Laplace
open Complex MeasureTheory MeasureTheory.Measure Filter Set LightlikePort
open scoped ComplexConjugate Topology
noncomputable section

theorem offdiagonal_nonzero_ae : ∀ᵐ X:Frame ∂SL2C.haar,X.val 0 1≠0 := by
  have hx:∀ᵐ w ∂(volume:Measure (Fin 3→ℂ)),w 0≠0 := by
    rw [ae_iff];simpa using volume_hyperplane (u:=1) (v:=0) (Or.inl one_ne_zero)
  have hz:∀ᵐ w ∂(volume:Measure (Fin 3→ℂ)),w 2≠0 := by
    rw [ae_iff];simpa using volume_hyperplane (u:=0) (v:=1) (Or.inr one_ne_zero)
  have H:∀ᵐ w ∂(volume:Measure (Fin 3→ℂ)),(bruhat w).val 0 1≠0 := by
    filter_upwards [hx,hz] with w ho hd;rw [bruhat_apply hd];exact ho
  have HH:∀ᵐ X:Frame ∂haarC,X.val 0 1≠0 := by
    rw [haarC,ae_map_iff measurable_bruhat.aemeasurable]
    · exact H.filter_mono (ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous ..))
    · exact (isOpen_ne_fun (continuous_entry 0 1) continuous_const).measurableSet
  rwa [haarC_eq_smul,ae_smul_measure_eq haarScalarFactor_haarC_ne_zero] at HH

theorem mismatch_entry (X:Frame) {ξ η:Spinor} (hx:sizeSq ξ=1) (hy:sizeSq η=1):
    mismatch X 1 ξ η=conj (((unitAxes (antipode η) ((sizeSq_antipode _).trans hy))⁻¹*X*unitAxes ξ hx).val 0 1) := by
  let V:=unitAxes (antipode η) ((sizeSq_antipode _).trans hy)
  let U:=unitAxes ξ hx
  have H : transport (V⁻¹*X*U) north=transport U (transport X (antipode η)) := by
    rw [transport_mul_frame,transport_mul_frame,axis_undo_star]
  have x1 : transport X (transport X⁻¹ ξ)=ξ := by rw [←transport_mul_frame,inv_mul_cancel];apply Prod.ext <;> simp [transport]
  have u1 : transport (1:Frame)⁻¹ (antipode η)=antipode η := by apply Prod.ext <;> simp [transport]
  calc
    _ = areaDet ξ (transport X (antipode η)) := by
      rw [mismatch,u1,←transport_determinant X (transport X⁻¹ ξ) (antipode η),x1]
    _ = areaDet north (transport (V⁻¹*X*U) north) := by
      rw [H,←transport_determinant U ξ (transport X (antipode η)),axes_back]
    _ = _ := by simp [north,areaDet,transport,U,V]

theorem generic_mismatch_ae {ξ η:Spinor} (hx:sizeSq ξ=1) (hy:sizeSq η=1):
    ∀ᵐ X:Frame ∂SL2C.haar,mismatch X 1 ξ η≠0 := by
  let V:=unitAxes (antipode η) ((sizeSq_antipode _).trans hy)
  let U:=unitAxes ξ hx
  letI : SL2C.haar.IsMulRightInvariant:=SL2C.haar_isMulRightInvariant
  have L:∀ᵐ X:Frame ∂SL2C.haar,(V⁻¹*X).val 0 1≠0 :=
    (measurePreserving_mul_left SL2C.haar V⁻¹).quasiMeasurePreserving.tendsto_ae.eventually (p:=fun X:Frame=>X.val 0 1≠0) offdiagonal_nonzero_ae
  have R:∀ᵐ X:Frame ∂SL2C.haar,(V⁻¹*(X*U)).val 0 1≠0 :=
    (measurePreserving_mul_right SL2C.haar U).quasiMeasurePreserving.tendsto_ae.eventually (p:=fun X:Frame=>(V⁻¹*X).val 0 1≠0) L
  filter_upwards [R] with X h
  rw [mismatch_entry X hx hy];change conj ((V⁻¹*X*U).val 0 1)≠0
  simpa [mul_assoc] using h

#print axioms offdiagonal_nonzero_ae
#print axioms generic_mismatch_ae
end
end LQG.SpinFoam.Laplace

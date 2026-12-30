import LQG.Continuum.HanFrameRephasing
import LQG.Continuum.HanOriginalIntegral
/-! The ordered lattice observable respects compact retagging before any
limit. At fixed boost positions, the equality survives averaging an
arbitrary Borel observation, rather than just an upper bound. -/
noncomputable section
open MeasureTheory Finset Matrix
open scoped ENNReal
namespace LQG.Continuum.HanPolar
open CubeStar BoostRadial PolarHaar LQG.Kinematics.Graph
variable {V:Type*}[Fintype V][AddCommGroup V]
def microModel (δ:Axis→V)(A:ℕ)(l g:ℝ)(X:Fld V)(U:Links V):ℂ:=
 ∏v:V,∏d:Plane,microFace δ A l g v d X U
theorem model_retag (δ:Axis→V)(A:ℕ)(l g:ℝ)(X:Fld V)(R:HRot V)(U:Links V):
 microModel δ A l g (retag X R) U=microModel δ A l g X (rotateLinks δ R U):=by
  unfold microModel;simp_rw [face_retag]
theorem original_global (δ:Axis→V)(A:ℕ)(l g:ℝ)(Y:BField V)(U:Links V):
 microModel δ A l g (fieldOf Y) U=model δ A l g (Y,U):=by
  apply prod_congr rfl;intro v _;apply prod_congr rfl;intro d _
  exact original_local _ _ _ _ _ _ (Y,U)
theorem model_slice (δ:Axis→V)(A:ℕ)(l g:ℝ)(Y:BField V):
 Measurable (fun U:Links V=>model δ A l g (Y,U)):=
 (model_meas δ A l g).comp (measurable_const.prodMk measurable_id)
theorem integrated_retag (δ:Axis→V)(A:ℕ)(l g:ℝ)(Y:BField V)(R:HRot V)
 {f:ℂ→ℝ≥0∞}(hf:Measurable f):
 (∫⁻U,f (microModel δ A l g (retag (fieldOf Y) R) U) ∂linkRotations V)=
 ∫⁻U,f (model δ A l g (Y,U)) ∂linkRotations V:=by
  simp_rw [model_retag,original_global]
  exact (linklaw δ R).lintegral_comp (hf.comp (model_slice δ A l g Y))
#print axioms model_retag
#print axioms integrated_retag
end LQG.Continuum.HanPolar

import LQG.SpinFoam.UndampedFaceDivergence
import LQG.SpinFoam.GaugeOrbitTransport
import LQG.SpinFoam.VariableFrameDensity

/-! The noncompact response with any fixed normalized incoming/outgoing
coherent rays has precisely the same full-group norm as its orbital average.
This follows from the left and *right* Haar invariances and Fubini, not from
claiming that the pointwise angular integrand is constant. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph Complex Filter Set MeasureTheory Edge Laplace LightlikePort
open scoped ENNReal
noncomputable section

def northRay:=ray (1:SU2)
def referenceFace(γ:ℝ)(n:ℕ)(G:Frame):ℂ:=physicalFace γ n 1 G northRay (reverseRay northRay)
def shiftedFrame(g:rotations)(G:Frame):Frame:=(embed g.1)⁻¹*(G*embed g.2)
theorem shift_face (γ:ℝ)(n:ℕ)(G:Frame)(g:rotations):
     physicalFace γ n 1 G (ray g.1) (reverseRay (ray g.2))=referenceFace γ n (shiftedFrame g G):=by
  have h(u:SU2):act u.val northRay=ray u:=by rw [northRay,←ray_mul,mul_one]
  have P:=coherent_face_relative n γ (1*embed g.1) (G*embed g.2) northRay (reverseRay northRay) (ray_unit _) (reverse_is_unit (ray_unit _))
  simp_rw [absorb_endpoints,dual_inv,h] at P
  simpa only [referenceFace,shiftedFrame,physicalFace,one_mul] using congrArg ((coherentPhase γ*((n:ℂ)+1))*·) P

theorem reference_meas(γ:ℝ)(n:ℕ):Measurable (referenceFace γ n):=relative_kernel_meas γ n _ _ (ray_unit _) (reverse_is_unit (ray_unit _))

theorem reference_power_translate (F:Frame→ℝ≥0∞)(g:rotations):
    (∫⁻G:Frame,F (shiftedFrame g G) ∂haarC)=∫⁻G:Frame,F G ∂haarC:=by
  rw [show (fun G=>F (shiftedFrame g G))=fun G=>(fun Y=>F ((embed g.1)⁻¹*Y)) (G*embed g.2) by rfl,
    lintegral_mul_right_eq_self (μ:=haarC) (fun Y=>F ((embed g.1)⁻¹*Y)) (embed g.2),lintegral_mul_left_eq_self]

theorem reference_power_diverges (γ:ℝ)(n:ℕ):
    (∫⁻G:Frame,ENNReal.ofReal (‖referenceFace γ n G‖^2) ∂haarC)=⊤:=by
  let d:ℝ≥0∞:=ENNReal.ofReal (((n:ℝ)+1)^2)
  let F(G:Frame):=ENNReal.ofReal (‖referenceFace γ n G‖^2)
  let J(G:Frame)(g:rotations):=d*F (shiftedFrame g G)
  have shiftC:Continuous (fun p:Frame×rotations=>shiftedFrame p.2 p.1):=
    ((compact_embed_cont.comp (continuous_fst.comp continuous_snd)).inv).mul
       (continuous_fst.mul (compact_embed_cont.comp (continuous_snd.comp continuous_snd)))
  have jm:Measurable (Function.uncurry J):=measurable_const.mul ((ENNReal.measurable_ofReal.comp ((reference_meas γ n).norm.pow_const 2)).comp shiftC.measurable)
  have fi(G:Frame):Integrable (polarizationPower γ n 1 G) rotationMeasure:=by
    have M:Measurable (polarizationPower γ n 1 G):=by
      change Measurable (fun g:rotations=>‖physicalFace γ n 1 G (ray g.1) (reverseRay (ray g.2))‖^2)
      simp_rw [shift_face];exact ((reference_meas γ n).norm.pow_const 2).comp
        (shiftC.comp (continuous_const.prodMk continuous_id)).measurable
    apply (integrable_const (μ:=rotationMeasure) (1:ℝ)).mono' M.aestronglyMeasurable
    apply Eventually.of_forall;intro g
    rw [polarizationPower,Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) (physical_norm_at_most_one γ n 1 G (ray_unit _) (reverse_is_unit (ray_unit _)))
  have e(G:Frame):ENNReal.ofReal (dressedReturn γ n G)=∫⁻g,J G g ∂rotationMeasure:=by
    rw [dressedReturn,ENNReal.ofReal_mul (sq_nonneg _),ofReal_integral_eq_lintegral_ofReal (fi G)
      (Eventually.of_forall fun g=>sq_nonneg _)]
    simp only [J,F,polarizationPower,shift_face]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have H:=physical_quadratic_diverges γ n
  simp_rw [e] at H
  rw [lintegral_lintegral_swap jm.aemeasurable] at H
  have inner(g:rotations):(∫⁻G:Frame,J G g ∂haarC)=d*(∫⁻G:Frame,F G ∂haarC):=by
    change (∫⁻G:Frame,d*F (shiftedFrame g G) ∂haarC)=_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,reference_power_translate]
  simp only [inner,lintegral_const,measure_univ, mul_one] at H
  by_contra h;exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr h)).ne H

theorem fixed_rays_quadratic (γ:ℝ)(n:ℕ){ξ η:Spinor}(hx:sizeSq ξ=1)(hy:sizeSq η=1):
  (∫⁻G:Frame,ENNReal.ofReal (‖physicalFace γ n 1 G ξ η‖^2) ∂haarC)=⊤:=by
  let g:rotations:=(lift ξ hx,lift (antipode η) ((sizeSq_antipode _).trans hy))
  have eta:reverseRay (antipode η)=η:=by simp [reverseRay,antipode]
  have e(G:Frame):physicalFace γ n 1 G ξ η=referenceFace γ n (shiftedFrame g G):=by
    simpa only [g,ray_lift,eta] using shift_face γ n G g
  simp_rw [e]
  rw [reference_power_translate (fun G=>ENNReal.ofReal (‖referenceFace γ n G‖^2)),reference_power_diverges]
#print axioms reference_power_diverges
#print axioms fixed_rays_quadratic
end
end LQG.SpinFoam.Magnetic

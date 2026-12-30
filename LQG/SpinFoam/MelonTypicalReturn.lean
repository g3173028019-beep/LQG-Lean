import LQG.SpinFoam.MelonProjectiveNull
import LQG.SpinFoam.MelonReducedControl

/-! Strict contractivity for almost every configuration of the *full*
uncut physical two-vertex measure.  The noncompact Lorentz frames need
not be generic and no transversality assumption is used: with the first
spinor and both frames fixed, saturation forces the second projective
point into at most one ray.  This does not furnish uniform integrability
at the exceptional locus. -/
namespace LQG.SpinFoam.Melon
open Complex MeasureTheory Filter
noncomputable section

lemma returned_ae_face (γ : ℝ) (e : Internal) :
    ∀ᵐ x ∂V, ‖returnPhase γ x e‖ < 1 := by
  have ms := measurableSet_lt (returned_meas γ e).norm
    (measurable_const : Measurable (fun _ : XY => (1 : ℝ)))
  apply (ae_prod_iff_ae_ae ms).mpr
  refine ae_of_all _ (fun x => ?_)
  have ms₂ : MeasurableSet {y : Point | ‖returnPhase γ (x,y) e‖ < 1} :=
    measurableSet_lt (((returned_meas γ e).comp (measurable_const.prodMk measurable_id)).norm)
      measurable_const
  apply (ae_prod_iff_ae_ae ms₂).mpr
  refine ae_of_all _ (fun G => ?_)
  let w := endpoint x e false
  have w₀ : w ≠ (0,0) := transport_ne_zero _ (chart_ne _)
  have N := projective_line_null (fixLast G e.1.1.1) w w₀
  have P := (Measure.quasiMeasurePreserving_eval (fun _ : Face => (volume : Measure ℂ))
    e.val).tendsto_ae.eventually (p := fun u => areaDet w
      (transport (fixLast G e.1.1.1) (chart u)) ≠ 0) N
  filter_upwards [P] with z hz
  apply strict_first
  change areaDet (transport (fixLast G e.1.1.1) (chart (z e))) w ≠ 0
  intro h
  apply hz
  calc areaDet w (transport (fixLast G e.1.1.1) (chart (z e)))
       = -areaDet (transport (fixLast G e.1.1.1) (chart (z e))) w := by
          unfold areaDet; ring
     _ = 0 := by rw [h,neg_zero]

theorem typical_returns (γ : ℝ) :
    ∀ᵐ x ∂V, ∀ e : Internal, ‖returnPhase γ x e‖ < 1 :=
  ae_all_iff.mpr (returned_ae_face γ)

#print axioms typical_returns
end
end LQG.SpinFoam.Melon

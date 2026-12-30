import LQG.SpinFoam.ReggeAdjointVolume
import LQG.SpinFoam.IntegrableVertexTail

/-! The nonnegative Bruhat chart calculation gives the actual complex
Haar integral, not just a total mass. Keep the four normalization
factors explicit when switching from the canonical Haar to the Bruhat
Haar in the local Hessian coefficient. -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix Set MeasureTheory LightlikePort Finset
open scoped Topology ENNReal BigOperators
noncomputable section
def groupPatch(X:Frame):Set Frame:=(fun h:Frame=>h*X⁻¹) ⁻¹' nodePatch chartStrip
def shiftedChart(X:Frame)(q:C3):Frame:=nodeChart (adjCoords q)*X
def stripVolume:Measure C3:=(volume.restrict chartStrip).withDensity (fun q=>ENNReal.ofReal (nodeWeight q))
theorem shifted_meas(X:Frame):Measurable (shiftedChart X):=((measurable_bruhat.comp bru_exp_continuous.measurable).comp adj_volume.measurable).mul_const X
theorem strip_weight_meas:Measurable (fun q:C3=>ENNReal.ofReal (nodeWeight q)):=by unfold nodeWeight;fun_prop
theorem shifted_push(X:Frame):
    stripVolume.map (shiftedChart X)=haarC.restrict (groupPatch X):=by
  apply Measure.ext_of_lintegral;intro F fm
  rw [lintegral_map fm (shifted_meas X),groupPatch,true_frame_haar X F fm]
  exact lintegral_withDensity_eq_lintegral_mul _ strip_weight_meas (fm.comp (shifted_meas X))
theorem complex_haar_patch(X:Frame)(F:Frame→ℂ)(fm:Measurable F):
    (∫g in groupPatch X,F g ∂haarC)=∫q in chartStrip,(nodeWeight q) • F (shiftedChart X q):=by
  rw [←shifted_push,integral_map (shifted_meas X).aemeasurable fm.aestronglyMeasurable]
  unfold stripVolume
  rw [integral_withDensity_eq_integral_toReal_smul strip_weight_meas (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  apply integral_congr_ae;apply ae_of_all;intro q
  dsimp only;rw [ENNReal.toReal_ofReal (show 0 ≤ nodeWeight q from (Real.exp_pos _).le)]
def haar4:Measure (Fin 4→Frame):=Measure.pi (fun _=>haarC)
def haarNorm:ℝ≥0∞:=Measure.haarScalarFactor haarC SL2C.haar
theorem normalized_four:haar4=haarNorm^4 • gaugeHaar:=by
  apply Measure.pi_eq
  intro s hs
  rw [Measure.smul_apply,smul_eq_mul,show gaugeHaar=Measure.pi (fun _:Fin 4=>SL2C.haar) by rfl,Measure.pi_pi]
  have ev(i:Fin 4):haarC (s i)=haarNorm*SL2C.haar (s i):=by
    change haarC (s i)=_;nth_rw 1 [haarC_eq_smul];rfl
  simp_rw [ev]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
theorem all_four_chart(X:Fin 4→Frame):
    (Measure.pi (fun _:Fin 4=>stripVolume)).map (fun q i=>shiftedChart (X i) (q i))=
    haar4.restrict (univ.pi (fun i=>groupPatch (X i))):=by
  haveI sf(i:Fin 4):SigmaFinite (stripVolume.map (shiftedChart (X i))):=by rw [shifted_push];infer_instance
  rw [Measure.pi_map_pi (fun i=>(shifted_meas (X i)).aemeasurable)]
  simp only [haar4,Measure.restrict_pi_pi,shifted_push]
#print axioms complex_haar_patch
#print axioms normalized_four
#print axioms all_four_chart
end
end LQG.SpinFoam.GroupHessian

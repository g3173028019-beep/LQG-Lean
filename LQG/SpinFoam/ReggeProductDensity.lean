import LQG.SpinFoam.ReggeBochnerHaar
import Mathlib.MeasureTheory.Integral.Pi

/-! Four independent physical Haar Jacobians multiply relative to the
unweighted local coordinate measure. The Radon–Nikodym identity is of
measures, hence applies to the joint, nonfactorized complex vertex
kernel. In particular it does not factorize the vertex Hessian. -/
namespace LQG.SpinFoam.GroupHessian
open MeasureTheory Set Finset
open scoped ENNReal BigOperators
noncomputable section
set_option backward.isDefEq.respectTransparency false in
theorem product_mass{n:ℕ}(μ:Fin n→Measure C3)[∀i,SigmaFinite (μ i)](f:Fin n→C3→ℝ≥0∞)(fm:∀i,Measurable (f i)):
  (∫⁻q:Fin n→C3,∏i,f i (q i) ∂Measure.pi μ)= ∏i,∫⁻v,f i v ∂μ i:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    let T:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>C3) 0
    have H:=((measurePreserving_piFinSuccAbove μ 0).symm).lintegral_comp_emb T.symm.measurableEmbedding (fun q=>∏i,f i (q i))
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,Fin.prod_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,Fin.cons_succ,Fin.zero_succAbove,cast_eq,Fin.cons_zero] at H
    simp only [Fin.prod_univ_succ];rw [←H]
    have M:Measurable (fun q:Fin n→C3=>∏i,f i.succ (q i)):=Finset.measurable_prod _ (fun i _=>(fm _).comp (measurable_pi_apply i))
    rw [lintegral_prod_mul (fm 0).aemeasurable M.aemeasurable,ih (fun i=>μ i.succ) (fun i=>f i.succ) (fun _=>fm _)]
def groupStrip:Set (Fin 4→C3):=univ.pi (fun _=>chartStrip)
def fourWeight(q:Fin 4→C3):ℝ:=∏i,nodeWeight (q i)
theorem four_pos(q:Fin 4→C3):0<fourWeight q:=prod_pos (fun i _=>Real.exp_pos _)
theorem four_weight_cont:Continuous fourWeight:=continuous_finsetProd _ (fun i _=>by unfold nodeWeight;fun_prop)
theorem four_density:
    Measure.pi (fun _:Fin 4=>stripVolume)=(volume.restrict groupStrip).withDensity (fun q=>ENNReal.ofReal (fourWeight q)):=by
  haveI :SigmaFinite stripVolume:=by unfold stripVolume;infer_instance
  apply Measure.pi_eq;intro s hs
  let base:Measure C3:=volume.restrict chartStrip
  have restr:(volume.restrict groupStrip).restrict (univ.pi s)=Measure.pi (fun i=>(base.restrict (s i))):=by
    change ((Measure.pi (fun _:Fin 4=>(volume:Measure C3))).restrict (univ.pi _)).restrict _=_
    rw [Measure.restrict_pi_pi,Measure.restrict_pi_pi]
  rw [withDensity_apply _ (.univ_pi hs),restr]
  have prod(q:Fin 4→C3):ENNReal.ofReal (fourWeight q)=∏i,ENNReal.ofReal (nodeWeight (q i)):=ENNReal.ofReal_prod_of_nonneg (fun _ _=>(Real.exp_pos _).le)
  simp_rw [prod]
  rw [product_mass (fun i=>base.restrict (s i)) (fun _ q=>ENNReal.ofReal (nodeWeight q)) (fun _=>strip_weight_meas)]
  apply prod_congr rfl;intro i _;exact (withDensity_apply _ (hs i)).symm
theorem complex_four_chart(X:Fin 4→Frame)(F:(Fin 4→Frame)→ℂ)(fm:Measurable F):
    (∫G in univ.pi (fun i=>groupPatch (X i)),F G ∂haar4)=
    ∫q in groupStrip, (fourWeight q) • F (fun i=>shiftedChart (X i) (q i)):=by
  have M:Measurable (fun (q:Fin 4→C3) i=>shiftedChart (X i) (q i)):=Measurable.of_eval (fun i=>(shifted_meas (X i)).comp (measurable_pi_apply i))
  rw [←all_four_chart,integral_map M.aemeasurable fm.aestronglyMeasurable,four_density,integral_withDensity_eq_integral_toReal_smul four_weight_cont.measurable.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (four_pos _).le]
#print axioms four_density
#print axioms complex_four_chart
end
end LQG.SpinFoam.GroupHessian

import LQG.SpinFoam.ReggeHaarPullback
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! The node acts on spinors by its adjoint: the physical coordinate
matrix is raw(q)†, not raw(q). Adjoint swaps raising/lowering parameters
and complex conjugates all three. This preserves real volume (and the
triangular Haar density) without assuming Euclidean volume on SL₂(C). -/
namespace LQG.SpinFoam.GroupHessian
open Complex Matrix MeasureTheory Set LightlikePort
open scoped ComplexConjugate ENNReal
noncomputable section
def swapBL:Fin 3 ≃ Fin 3:=Equiv.swap 0 1
def permBL:C3→C3:=MeasurableEquiv.piCongrLeft (fun _:Fin 3=>ℂ) swapBL
def adjCoords(q:C3):C3:=fun i=>conj (permBL q i)
theorem adj_formula(q:C3):adjCoords q=![conj (q 1),conj (q 0),conj (q 2)]:=by
  ext i;fin_cases i <;>rfl
theorem adj_inv(q:C3):adjCoords (adjCoords q)=q:=by
  rw [adj_formula,adj_formula q];ext i;fin_cases i <;>simp
theorem adj_volume:MeasurePreserving adjCoords volume volume:=by
  have b:MeasurePreserving (fun q:C3=>fun i=>conj (q i)) volume volume:=volume_preserving_pi (fun _=>Complex.conjLIE.measurePreserving)
  exact b.comp (volume_measurePreserving_piCongrLeft (fun _:Fin 3=>ℂ) swapBL)
theorem adj_node(q:C3):(nodeChart (adjCoords q)).val=(nodeChart q).valᴴ:=by
  simp only [nodeChart,triangular_bruhat,adj_formula]
  ext i j;fin_cases i <;>fin_cases j <;>simp [raw,toJet,h,hi,conjTranspose_apply,Complex.star_def,←Complex.exp_conj] <;>ring
theorem adj_weight(q:C3):nodeWeight (adjCoords q)=nodeWeight q:=by simp [adj_formula,nodeWeight]
theorem adj_strip(q:C3):adjCoords q∈chartStrip ↔ q∈chartStrip:=by
  simp only [adj_formula,chartStrip,mem_setOf_eq,Matrix.cons_val,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one,conj_im];constructor <;> rintro ⟨h,k⟩ <;> constructor <;>linarith
theorem true_frame_haar (X:SL2C)(F:SL2C→ℝ≥0∞)(fm:Measurable F):
    (∫⁻g in (fun h:SL2C=>h*X⁻¹) ⁻¹' nodePatch chartStrip,F g ∂haarC)=
     ∫⁻q in chartStrip,ENNReal.ofReal (nodeWeight q)*F (nodeChart (adjCoords q)*X):=by
  have weightM:Measurable nodeWeight:=by unfold nodeWeight;fun_prop
  have chartM:Measurable nodeChart:=measurable_bruhat.comp bru_exp_continuous.measurable
  let A:=fun q:C3=>ENNReal.ofReal (nodeWeight q)*F (nodeChart q*X)
  have am:Measurable A:=weightM.ennreal_ofReal.mul (fm.comp (chartM.mul_const X))
  have sm:=chart_strip_open.measurableSet
  rw [right_frame sm (fun _ h=>h) X F fm,←lintegral_indicator sm,←lintegral_indicator sm]
  change (∫⁻q,chartStrip.indicator A q)=_
  rw [←adj_volume.lintegral_comp (am.indicator sm)]
  apply lintegral_congr;intro q
  by_cases e:q∈chartStrip
  · simp [(adj_strip q).mpr e,e,A,adj_weight]
  · have no:adjCoords q∉chartStrip:=mt (adj_strip q).mp e
    simp [no,e]
#print axioms adj_node
#print axioms true_frame_haar
end
end LQG.SpinFoam.GroupHessian

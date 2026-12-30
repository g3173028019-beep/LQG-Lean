import LQG.Continuum.HanOneStepBoundaryGram
import LQG.Continuum.HanCollapsedTimePeriod
import LQG.Continuum.HanOneStepConditionalTrace
import LQG.Continuum.HanMicroscopicTransferMatrix
/-! A one-period clock has time translation zero and all three genuine
space directions. Bound any physical Gram-basis diagonal by the actual
finite one-period absolute partition; no positivity of the one-step
transfer or of its spatial interaction has been used. -/
noncomputable section
open Set Complex Finset MeasureTheory
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar LQG.SpinFoam LQG.SpinFoam.LightlikePort
variable {S:Type*}[Fintype S][AddCommGroup S]
theorem diagonal_bound (D:Fin 3→S){A:ℕ}(ha:3≤ A){l:ℝ}(p:0<l)(g:ℝ)(F:Features (seam D A l g false)):
 (∑j,‖transferMatrix D F j j‖)≤∫X,‖fullModel (base D) A l g X‖ ∂siteMeasure S:=by
  let μ:=spaceLaw S;let ν:=timeLaw S
  let B:=fun z:SpatialData S×(TimeData S×TimeData S)=>buildLayer z.1 z.2.1 z.2.2
  let W:=fun s:SpatialData S=>spatial D A l g (buildLayer s 1 1)
  let v:=fun j (s:SpatialData S)(u:TimeData S)=>F.row j (buildLayer s u 1)
  have law:MeasurePreserving B (μ.prod (ν.prod ν)) (siteMeasure S):=two_temporal_law S
  have eq(j:Fin F.size)(z:SpatialData S×(TimeData S×TimeData S)):oneRow D F j j (B z)=signedFiber W v j z:=by
    unfold oneRow B;simp only [build_mirror,spatial_source D A l g z.1 z.2.1 z.2.2,feature_source D F z.1 z.2.1 z.2.2 j,feature_source D F z.1 z.2.2 z.2.1 j]
    unfold signedFiber W v;ring
  have I(j):Integrable (signedFiber W v j) (μ.prod (ν.prod ν)):=by
    have h:=law.integrable_comp_of_integrable (physical_rows_L1 D ha p g F j j)
    change Integrable (fun z=>oneRow D F j j (B z)) _ at h;simpa only [eq] using h
  have diag(j):transferMatrix D F j j=∫z,signedFiber W v j z ∂μ.prod (ν.prod ν):=by
    unfold transferMatrix;rw [←law.map_eq,integral_map law.measurable.aemeasurable (by rw [law.map_eq];exact (physical_rows_L1 D ha p g F j j).aestronglyMeasurable : AEStronglyMeasurable (oneRow D F j j) _)];simp only [eq]
  have right:(∫X,‖fullModel (base D) A l g X‖ ∂siteMeasure S)=∫z,‖∑j,signedFiber W v j z‖ ∂μ.prod (ν.prod ν):=by
    rw [←law.map_eq,integral_map law.measurable.aemeasurable (full_cont _ _ _ _).norm.aestronglyMeasurable]
    simp_rw [←one_period_sum D F,eq]
  simp only [diag,right];exact conditional_diagonal_bound W v I
#print axioms diagonal_bound
end LQG.Continuum.HanReflect

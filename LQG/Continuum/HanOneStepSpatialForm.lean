import LQG.Continuum.HanOneStepBoundaryGram
import LQG.Continuum.HanMicroscopicTransferMatrix
/-! Exact one-step boundary form for all genuine seam probes, obtained by
integrating independently the two temporal SL(2,C) half-frames at every
spatial site. The remaining spatial weight is real but is not squared. -/
noncomputable section
open MeasureTheory Finset Complex Matrix
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar
variable {S:Type*}[Fintype S][AddCommGroup S]
def integratedChannel (D:Fin 3→S){A:ℕ}{l g:ℝ}(F:Features (seam D A l g false))(j:Fin F.size)(s:SpatialData S):ℂ:=
 ∫u,F.row j (buildLayer s u 1) ∂timeLaw S
def spatialMoment (D:Fin 3→S){A:ℕ}{l g:ℝ}(F:Features (seam D A l g false))(i j:Fin F.size)(s:SpatialData S):ℂ:=
 spatial D A l g (buildLayer s 1 1)*(integratedChannel D F i s*conj (integratedChannel D F j s))
theorem microscopic_spatial_form (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(F:Features (seam D A l g false))(i j:Fin F.size):
 Integrable (spatialMoment D F i j) (spaceLaw S) ∧ transferMatrix D F i j=∫s,spatialMoment D F i j s ∂spaceLaw S:=by
  let B:=fun z:SpatialData S×(TimeData S×TimeData S)=>buildLayer z.1 z.2.1 z.2.2
  let lft:=fun z=>oneRow D F i j (B z)
  have h:=two_temporal_law S
  have I:Integrable lft ((spaceLaw S).prod ((timeLaw S).prod (timeLaw S))):=h.integrable_comp_of_integrable (physical_rows_L1 D ha p g F i j)
  have inner(s:SpatialData S):(∫r,lft (s,r) ∂(timeLaw S).prod (timeLaw S))=spatialMoment D F i j s:=by
    have e(r:TimeData S×TimeData S): lft (s,r)=spatial D A l g (buildLayer s 1 1)*(F.row i (buildLayer s r.1 1)*conj (F.row j (buildLayer s r.2 1))):=by
      unfold lft B oneRow;dsimp only;rw [build_mirror,spatial_source D A l g s r.1 r.2,feature_source D F s r.1 r.2 i,feature_source D F s r.2 r.1 j];ring
    simp_rw [e];rw [integral_const_mul,integral_prod_mul (fun u=>F.row i (buildLayer s u 1)) (fun u=>conj (F.row j (buildLayer s u 1))),integral_conj];rfl
  constructor
  · simpa only [inner] using I.integral_prod_left
  · unfold transferMatrix;rw [←h.map_eq,integral_map h.measurable.aemeasurable (by rw [h.map_eq];exact (physical_rows_L1 D ha p g F i j).aestronglyMeasurable : AEStronglyMeasurable (oneRow D F i j) _)]
    change (∫z,lft z ∂(spaceLaw S).prod ((timeLaw S).prod (timeLaw S)))=_
    rw [integral_prod _ I];simp only [inner]
theorem one_step_quadratic (D:Fin 3→S){A:ℕ}(ha:3≤A){l:ℝ}(p:0<l)(g:ℝ)(F:Features (seam D A l g false))(v:Fin F.size→ℂ):
 (∑i,∑j,conj (v i)*transferMatrix D F i j*v j)=
 ∫s,spatial D A l g (buildLayer s 1 1)*(Complex.normSq (∑i,conj (v i)*integratedChannel D F i s):ℝ) ∂spaceLaw S:=by
  have E(s:SpatialData S):spatial D A l g (buildLayer s 1 1)*(Complex.normSq (∑i,conj (v i)*integratedChannel D F i s):ℝ)=
    ∑i,∑j,conj (v i)*spatialMoment D F i j s*v j:=by
    rw [←Complex.mul_conj];simp only [map_sum,map_mul,starRingEnd_self_apply,Finset.sum_mul,Finset.mul_sum,spatialMoment]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  have I(i j):Integrable (fun s=>conj (v i)*spatialMoment D F i j s*v j) (spaceLaw S):=((microscopic_spatial_form D ha p g F i j).1.const_mul _).mul_const _
  simp_rw [E];rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>I i j))]
  simp_rw [integral_finsetSum _ (fun j _=>I _ j),integral_mul_const,integral_const_mul,←(microscopic_spatial_form D ha p g F _ _).2]
#print axioms microscopic_spatial_form
#print axioms one_step_quadratic
end LQG.Continuum.HanReflect

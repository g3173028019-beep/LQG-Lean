import LQG.Continuum.HanPhysicalWilsonCenter
import LQG.Continuum.HanRectangularCocycle
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
/-! Microscopic rooted compact-link laws from the actual absolute
Lorentzian lattice. Every successive finite torus is pulled back to the
same Z⁴ graph before considering weak accumulation; the original boosts
are integrated, not discarded in the microscopic measure. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
universe u
namespace LQG.Continuum.HanBulk
open CubeStar HanPolar Pocket CenterResidue LQG.Kinematics.Graph
variable {V:Type*}[Fintype V][AddCommGroup V]
def polarDensity (δ:Axis→V)(t g:ℝ)(m:ℕ):Measure (Both V):=(absMass δ t g m)⁻¹ • (originalMeasure V).withDensity (fun Y=>‖model δ (3*m+1) (t^3/4) g Y‖ₑ)
theorem polar_density_prob (δ:Axis→V){t:ℝ}(ht:t∈band)(g:ℝ){m:ℕ}(hm:1 ≤ m):IsProbabilityMeasure (polarDensity δ t g m):=by
  refine ⟨?_⟩
  have h:=ENNReal.toReal_pos_iff.mp (absMass_real_pos ht δ g hm)
  rw [polarDensity,Measure.smul_apply,smul_eq_mul,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←polar_absolute]
  exact ENNReal.inv_mul_cancel h.1.ne' h.2.ne
theorem density_cost (δ:Axis→V)(t g:ℝ)(m:ℕ){E:Set (Both V)}(e:MeasurableSet E):
 (polarDensity δ t g m).real E=polarProb δ t g m E:=by
  simp only [polarDensity,measureReal_def,polarProb,polar_absolute,Measure.smul_apply,smul_eq_mul,withDensity_apply _ e,ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_inv_mul]
def drawnField (δ:Axis→V)(v:V)(Y:Both V):Cube.GaugeField:=RectFlux.pull δ Y.2 v
theorem field_cont (δ:Axis→V)(v:V):Continuous (drawnField δ v):=by
  apply continuous_pi;intro x;apply continuous_pi;intro i;change Continuous (fun Y:Both V=>Y.2 (v+RectFlux.shift δ x,i));exact (continuous_apply _).comp continuous_snd
def latticeLaw (δ:Axis→V)(v:V){t:ℝ}(ht:t∈band)(g:ℝ)(m:ℕ):ProbabilityMeasure Cube.GaugeField:=
 ProbabilityMeasure.map (⟨polarDensity δ t g (m+1),polar_density_prob δ ht g (Nat.succ_pos m)⟩:ProbabilityMeasure (Both V)) (drawnField δ v)
def faceOf (x:Cube.Site)(d:Plane)(W:Cube.GaugeField):SU2:=Cube.squareAt W x (firstAxis d) (secondAxis d)
theorem face_cont (x:Cube.Site)(d:Plane):Continuous (faceOf x d):=by unfold faceOf Cube.squareAt Cube.square;fun_prop
theorem lift_face (δ:Axis→V)(v:V)(x:Cube.Site)(d:Plane)(Y:Both V):
 faceOf x d (drawnField δ v Y)=squareHol δ (v+RectFlux.shift δ x) d Y.2:=
 (RectFlux.pull_square ..).trans (RectFlux.positive_orientation ..)
theorem lifted_cost (δ:Axis→V)(v:V){t:ℝ}(ht:t∈band)(g:ℝ)(m:ℕ)(x:Cube.Site)(d:Plane){E:Set SU2}(e:MeasurableSet E):
 (latticeLaw δ v ht g m).toMeasure.real ((faceOf x d) ⁻¹' E)=polarProb δ t g (m+1) (linkEvent δ (v+RectFlux.shift δ x,d) E):=by
  let S:=faceOf x d ⁻¹' E
  have sm:MeasurableSet S:=(face_cont x d).measurable e
  have pre:drawnField δ v ⁻¹' S=linkEvent δ (v+RectFlux.shift δ x,d) E:=by ext Y;exact Set.mem_preimage.trans (Set.mem_preimage.trans (by rw [lift_face];rfl))
  change (Measure.map (drawnField δ v) (polarDensity δ t g (m+1))).real S=_
  rw [measureReal_def,Measure.map_apply (field_cont δ v).measurable sm]
  change (polarDensity δ t g (m+1)).real (drawnField δ v ⁻¹' S)=_
  rw [density_cost _ _ _ _ ((field_cont δ v).measurable sm),pre]
def lossOf (x:Cube.Site)(d:Plane)(W:Cube.GaugeField):ℝ:=1-|wilson 1 (faceOf x d W)|
theorem loss_cont (x:Cube.Site)(d:Plane):Continuous (lossOf x d):=by
  unfold lossOf;exact (continuous_const (y:=(1:ℝ))).sub (((wilson_cont 1).comp (face_cont x d)).abs)
theorem loss_in_unit (x:Cube.Site)(d:Plane)(W:Cube.GaugeField):0 ≤ lossOf x d W ∧ lossOf x d W ≤ 1:=
 ⟨sub_nonneg.mpr (half_abs_le _),sub_le_self _ (abs_nonneg _)⟩
theorem mean_loss (δ:Axis→V)(v:V){t:ℝ}(ht:t∈band)(g:ℝ)(m:ℕ)(x:Cube.Site)(d:Plane){a:ℝ}(ap:0<a):
 (∫W,lossOf x d W ∂(latticeLaw δ v ht g m).toMeasure) ≤ a+polarProb δ t g (m+1) (linkEvent δ (v+RectFlux.shift δ x,d) {U|a ≤ 1-|wilson 1 U|}):=by
  let μ:Measure Cube.GaugeField:=(latticeLaw δ v ht g m).toMeasure
  let E:Set SU2:={U|a ≤ 1-|wilson 1 U|}
  have be:MeasurableSet E:=measurableSet_le measurable_const (continuous_const.sub (wilson_cont 1).abs).measurable
  let S: Set Cube.GaugeField:=faceOf x d ⁻¹' E
  have sm:MeasurableSet S:=(face_cont x d).measurable be
  have integ:Integrable (lossOf x d) μ:=(loss_cont x d).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi:Integrable (S.indicator (1:Cube.GaugeField→ℝ)) μ:=(integrable_const (1:ℝ)).indicator sm
  have point(W:Cube.GaugeField):lossOf x d W ≤ a+S.indicator (1:Cube.GaugeField→ℝ) W:=by
    by_cases y:W∈S
    · rw [Set.indicator_of_mem y];change lossOf x d W ≤ a+1;linarith only [ap,(loss_in_unit x d W).2]
    · rw [Set.indicator_of_notMem y,add_zero];exact (lt_of_not_ge y).le
  have h:=integral_mono integ ((integrable_const a).add hi) point
  change (∫W,lossOf x d W ∂μ) ≤ ∫W,a+S.indicator (1:Cube.GaugeField→ℝ) W ∂μ at h
  rw [integral_add (integrable_const a) hi,integral_const,integral_indicator_one sm] at h
  have unit:μ.real Set.univ=1:=by simp [measureReal_def,μ]
  rw [unit,one_smul] at h;exact h.trans_eq (by rw [←lifted_cost δ v ht g m x d be])
#print axioms lifted_cost
#print axioms mean_loss
end LQG.Continuum.HanBulk

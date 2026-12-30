import LQG.Kinematics.ALRealAllPathFullSupport
import LQG.Kinematics.AnalyticMeshManifoldRealGaussLaw
/-! The existing matrix-gauge proof concerned the raw *coordinate*
sigma algebra. Here every, including discontinuous, fixed vertex
gauge preserves the genuine compact Radon AL measure on the larger
product Borel sigma algebra; the true consistency carrier is stable.
The ordinary locked Mathlib dependency gate remains unchanged. -/
noncomputable section
open Set Function Filter MeasureTheory
open scoped Topology
namespace LQG.Kinematics.Graph.ManifoldAL.RadonModel
open LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.RadIndex
attribute [local instance] completeSigma completeBorel completeCompact completeT2
variable {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace Three M]
def rotation (g:M→SU2)(x:Whole M):Whole M:=ULift.up (Gauss.leftRight g x.down)
theorem continuous_rot (g:M→SU2):Continuous (rotation g):=
 continuous_uliftUp.comp (continuous_pi (fun i=>
   (continuous_const.mul ((continuous_apply i).comp continuous_uliftDown)).mul continuous_const))
def rotHomeo (g:M→SU2):Whole M ≃ₜ Whole M where
 toFun:=rotation g
 invFun:=rotation (fun p=>(g p)⁻¹)
 left_inv:=by intro x;apply ULift.ext;funext e;simp [rotation,Gauss.leftRight,mul_assoc]
 right_inv:=by intro x;exact congrArg ULift.up (Gauss.inv_apply g x.down)
 continuous_toFun:=continuous_rot g
 continuous_invFun:=continuous_rot _
theorem radon_invariant (g:M→SU2):MeasurePreserving (rotation g) (measure (M:=M)) measure:=by
 refine ⟨(continuous_rot g).measurable,?_⟩
 letI:((measure (M:=M)).map (rotation g)).Regular:=
   Measure.Regular.map (μ:=measure) (rotHomeo g)
 apply regular_unique law ULift.up tested
 intro f
 rw [integral_map (continuous_rot g).aemeasurable f.continuous.aestronglyMeasurable]
 let F:C(Whole M,ℝ):=f.comp ⟨rotation g,continuous_rot g⟩
 change (∫x:Whole M,F x ∂measure)=_
 rw [continuous_moments law ULift.up tested F]
 exact (Gauss.preserves g).integral_comp (tested f).aestronglyMeasurable
theorem true_rot (g:M→SU2){x:Whole M}(good:x∈C):rotation g x∈C:=by
 intro J
 obtain ⟨v,hv⟩:=good J
 refine ⟨Gauss.turn (Gauss.rotations J g) _ v,?_⟩
 have eq:=congrFun (Gauss.diagram J g) v
 change (chart J).observe (Gauss.turn (Gauss.rotations J g) _ v)=Gauss.partial J g (finiteRead J x)
 rw [←hv];exact eq.symm
def orbitMap (x:Whole M)(good:x∈C):(M→SU2)→C (M:=M):=fun g=>⟨rotation g x,true_rot g good⟩
theorem orbit_cont (x:Whole M)(good:x∈C):Continuous (orbitMap x good):=by
 apply Continuous.subtype_mk
 apply continuous_uliftUp.comp
 apply continuous_pi;intro e
 exact ((continuous_apply (e.path 0)).mul continuous_const).mul (continuous_apply (e.path 1)).inv
end LQG.Kinematics.Graph.ManifoldAL.RadonModel

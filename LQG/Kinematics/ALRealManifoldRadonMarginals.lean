import LQG.Kinematics.ALRealRadonLaw
import LQG.Kinematics.AnalyticMeshManifoldCylinderMeasure
import Mathlib.Topology.Constructions
import Mathlib.MeasureTheory.Measure.RegularityCompacts
/-! Matrix SU(2), all genuine local arcs of the physical manifold,
and its actual common-graph probability. The ULift is solely to
keep the larger product-Borel measure distinct from the original
coordinate sigma algebra on the otherwise identical sample set. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology CompactlySupported
namespace LQG.Kinematics.Graph.ManifoldAL.RadonModel
open LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.RadIndex
variable {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace Three M]
abbrev Whole (M:Type)[TopologicalSpace M][T2Space M][ChartedSpace Three M]:=
 ULift.{0} (Arc M→SU2)
local instance completeSigma:MeasurableSpace (Whole M):=borel _
local instance completeBorel:BorelSpace (Whole M):=⟨rfl⟩
local instance completeCompact:CompactSpace (Whole M):=Homeomorph.ulift.symm.compactSpace
local instance completeT2:T2Space (Whole M):=Homeomorph.ulift.symm.t2Space
theorem tested (f:C(Whole M,ℝ)):Measurable (fun a:Arc M→SU2=>f (ULift.up a)):=by
 exact observed_measurable (fun a:Arc M→SU2=>a) measurable_pi_apply (fun _=>1)
   (f.comp ⟨ULift.up,continuous_uliftUp⟩)
def measure:Measure (Whole M):=radon (law (M:=M)) ULift.up tested
instance regular:(measure (M:=M)).Regular:=by unfold measure;infer_instance
instance prob:IsProbabilityMeasure (measure (M:=M)):=by unfold measure;infer_instance
def finiteRead (J:Finset (Arc M))(x:Whole M):J→SU2:=fun j=>x.down j
theorem read_cont (J:Finset (Arc M)):Continuous (finiteRead J):=
 continuous_pi fun j=>(continuous_apply (j:Arc M)).comp continuous_uliftDown
theorem actual_matrix_moments (J:Finset (Arc M))(f:C((J→SU2),ℝ)):
 (∫x:Whole M,f (finiteRead J x) ∂measure)=∫A,f A ∂(chart J).law:=by
 let t:C(Whole M,ℝ):=f.comp ⟨finiteRead J,read_cont J⟩
 calc
  _=∫a:Arc M→SU2,f (J.restrict a) ∂law:=continuous_moments law ULift.up tested t
  _=_:=(actual_marginals J).integral_comp f.continuous.aestronglyMeasurable
theorem actual_matrix_marginal (J:Finset (Arc M)):
 (measure (M:=M)).map (finiteRead J)=(chart J).law:=by
 letI : IsProbabilityMeasure ((measure (M:=M)).map (finiteRead J)):=
   (Measure.isProbabilityMeasure_map_iff (read_cont J).aemeasurable).2 inferInstance
 apply Measure.ext_of_integral_eq_on_compactlySupported
 intro f
 rw [integral_map (read_cont J).aemeasurable f.continuous.aestronglyMeasurable]
 exact actual_matrix_moments J f.toContinuousMap
end LQG.Kinematics.Graph.ManifoldAL.RadonModel

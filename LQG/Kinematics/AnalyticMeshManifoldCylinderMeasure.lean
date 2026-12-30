import LQG.Kinematics.AnalyticMeshManifoldKolmogorov
import LQG.Kinematics.AnalyticMeshRealThreeManifolds
import LQG.Kinematics.AnalyticMeshRealKolmogorovAL
/-! Pinned-Mathlib ordinary matrix SU(2) AL law, now on the local arcs
of an arbitrary Hausdorff spatial three-manifold. Construct the measure
from the physically certified matrix-Haar preserving refinement diagrams.
Product/cylinder sigma-algebra only. Concatenated edge words are obtained
by an actual measurable pushforward, not independent resampling. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL
open MeasureTheory
open LQG.Kinematics.AnalyticMesh
open LQG.Kinematics.AnalyticMesh.ManifoldReal
open GeneralAnalyticAL (cube tupleQuat toMove toWord evaluated transported quat_injective)
open WilsonMatrix.HiddenLink (quaternion)
variable {M:Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Three M]
def edges (J:Finset (Arc M)):=J.toList.map Arc.edge
def mesh (J:Finset (Arc M)):AtlasGeom.Graph (edges J):=Classical.choose (physical_joint_graph J.toList [])
theorem includes (J:Finset (Arc M))(i:J):i.val.edge∈edges J:=List.mem_map.mpr ⟨i.val,Finset.mem_toList.mpr i.property,rfl⟩
theorem extends_edges {I J:Finset (Arc M)}(s:J⊆I):∀p∈edges J,p∈edges I:=by
 intro p h;obtain ⟨a,mem,rfl⟩:=List.mem_map.mp h
 exact List.mem_map.mpr ⟨a,Finset.mem_toList.mpr (s (Finset.mem_toList.mp mem)),rfl⟩
def chart (J:Finset (Arc M)):Refine.Chart J where
 edges:=cube (AtlasGeom.width (mesh J))
 path:=fun i=>toWord (AtlasGeom.expression (mesh J) i.val.edge (includes J i))
theorem evaluated_chart (J:Finset (Arc M))(i:J)(A:(cube (AtlasGeom.width (mesh J))).Config):
 quaternion ((chart J).observe A i)=AtlasGeom.query (mesh J) (tupleQuat _ A) i.val.edge (includes J i):=
 (evaluated (AtlasGeom.expression (mesh J) _ _) A).trans (AtlasGeom.eval_query ..)
def atlas:Refine.Atlas (Arc M) where
 chart:=chart
 compatible:=by
   intro I J sub
   obtain ⟨n,l,r,same⟩:=AtlasGeom.manifold_Kolmogorov RealEdges.real_complete (mesh J) (mesh I) (extends_edges sub) (charted I.toList)
   refine ⟨cube n,toMove l,toMove r,?_⟩
   intro A i;apply quat_injective
   rw [evaluated_chart,evaluated_chart,transported,transported];exact same (tupleQuat n A) i.val.edge (includes J i)
def law:Measure (Arc M→SU2):=(atlas (M:=M)).measure
instance probability:IsProbabilityMeasure (law (M:=M)):=inferInstanceAs (IsProbabilityMeasure (atlas (M:=M)).measure)
theorem actual_marginals (J:Finset (Arc M)):MeasurePreserving J.restrict law (chart J).law:=atlas.marginal J
theorem measure_unique (ν:Measure (Arc M→SU2))(h:∀J:Finset (Arc M),ν.map J.restrict=(chart J).law):ν=law:=atlas.unique ν h

abbrev Route (J:Type):=List (J×Bool)
def travel {J:Type}(A:J→SU2)(w:Route J):SU2:=(w.map (fun x=>if x.2 then A x.1 else (A x.1)⁻¹)).prod
theorem travel_meas {J:Type}(w:Route J):Measurable (fun A:J→SU2=>travel A w):=by
 induction w with
 | nil=>exact measurable_const
 | cons x xs ih=>
   obtain ⟨j,b⟩:=x;cases b <;> simp only [travel,List.map_cons,List.prod_cons,Bool.false_eq_true,if_false,if_true] at ih ⊢ <;>
     first | exact (measurable_pi_apply j).inv.mul ih | exact (measurable_pi_apply j).mul ih
def routeConnection {J:Type}(A:J→SU2):Route J→SU2:=travel A
theorem route_meas {J:Type}:Measurable (routeConnection (J:=J)):=measurable_pi_iff.mpr travel_meas
def routeLaw:Measure (Route (Arc M)→SU2):=(law (M:=M)).map routeConnection
instance routeProbability:IsProbabilityMeasure (routeLaw (M:=M)):= (Measure.isProbabilityMeasure_map_iff route_meas.aemeasurable).2 inferInstance
theorem actual_concatenate {J:Type}(A:J→SU2)(v w:Route J):travel A (v++w)=travel A v*travel A w:=by simp [travel]
theorem actual_retract {J:Type}(A:J→SU2)(j:J)(v w:Route J):
 travel A (v++[(j,true),(j,false)]++w)=travel A (v++w):=by simp [actual_concatenate,travel]
#print axioms actual_marginals
#print axioms measure_unique
#print axioms actual_retract
end LQG.Kinematics.Graph.ManifoldAL

import LQG.Kinematics.AnalyticMeshFaceNamedPivots
import LQG.Kinematics.AnalyticMeshRealFaceResolution
import LQG.Kinematics.AnalyticMeshRealShrinkingWilsonLaw
import Mathlib.Probability.Independence.Basic
/-! Pinned source: real explicitly named face-matrix law, including a
finite family of geometrically independent original analytic arcs that
need not have been presented as a pre-existing atlas basis. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.FaceLaw
open MeasureTheory Set ProbabilityTheory
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open FaceElimination (Cut Surface steps)
open ArcMarginals (readTuple)
attribute [local instance] Classical.decEq
variable {E F V M Ω:Type}[TopologicalSpace M][T2Space M][ChartedSpace Three M][MeasurableSpace Ω]
theorem arcs_product [Fintype E](edge:E→Arc M)(sep:∀{i j:E},i≠j→AtlasGeom.endpointOnly (edge i).edge (edge j).edge):
 MeasurePreserving (fun A:Arc M→SU2=>fun i=>A (edge i)) law (graphHaar E):=by
 let J:Finset (Arc M):=Finset.univ.image edge
 let include: E→J:=fun e=>⟨edge e,Finset.mem_image.mpr ⟨e,Finset.mem_univ _,rfl⟩⟩
 let ps:=(Finset.univ:Finset E).toList
 let read:=fun A:Arc M→SU2=>fun i=>A (edge i)
 have m:Measurable read:=measurable_pi_iff.mpr (fun i=>measurable_pi_apply _)
 have single:=SpatialPW.actual_samples J include ps ((Finset.nodup_toList _).imp (fun h=>sep h))
 refine ⟨m,(Measure.pi_eq (μ:=fun _:E=>H) ?_).symm⟩;intro s sm
 rw [Measure.map_apply m (MeasurableSet.univ_pi sm)]
 have sets:read⁻¹' (Set.pi Set.univ s)=(fun A=>readTuple (read A) ps)⁻¹' Tiny.box s ps:=by
   ext A;change read A∈Set.pi Set.univ s ↔ readTuple (read A) ps∈Tiny.box s ps
   rw [Tiny.read_box];simp [ps,Set.mem_pi]
 rw [sets,single.measure_preimage (Tiny.box_meas s ps (fun i _=>sm i)).nullMeasurableSet,Tiny.box_measure]
 exact Finset.prod_map_toList _ _
theorem coordinates [Fintype E][Fintype F](idx:F→E)(inj:Function.Injective idx):
 MeasurePreserving (fun a:E→SU2=>fun f=>a (idx f)) (graphHaar E) (graphHaar F):=by
 let map:=fun f:F=>fun a:E→SU2=>a (idx f)
 have independent:iIndepFun (fun i:E=>fun a:E→SU2=>a i) (graphHaar E):=
   iIndepFun_pi (μ:=fun _:E=>H) (X:=fun _=>id) (fun _=>aemeasurable_id)
 have sub:iIndepFun map (graphHaar E):=independent.precomp inj
 have one (f:F):MeasurePreserving (map f) (graphHaar E) H:=measurePreserving_eval (fun _:E=>H) (idx f)
 refine ⟨measurable_pi_iff.mpr (fun f=>(one f).measurable),?_⟩
 exact (sub.map_fun_eq_pi_map (fun f=>(one f).measurable.aemeasurable)).trans (congrArg Measure.pi (funext (fun f=>(one f).map_eq)))
theorem genuine_faces [Fintype E][Fintype F](G:Surface V E F)(a:Ω→E→SU2)(μ:Measure Ω)(h:MeasurePreserving a μ (graphHaar E)):
 MeasurePreserving (fun x f=>travel (a x) (steps (G.perimeter f))) μ (graphHaar F):=by
 let xs:=(Finset.univ:Finset F).toList
 obtain ⟨p,v⟩:=G.sheet.plan xs (Finset.nodup_toList _)
 let label:=fun f:F=>(⟨f,by simp [xs]⟩:{f:F//f∈xs})
 let pivot:=fun f:F=>(v.named (label f)).pivot
 have inj:Function.Injective pivot:=fun _ _ eq=>congrArg Subtype.val (v.named_slots eq)
 have equal:(fun a:E→SU2=>fun f:F=>a (pivot f))∘whole p∘a=(fun x f=>travel (a x) (steps (G.perimeter f))):=by
   funext x f;obtain ⟨member,name⟩:=v.named_spec (label f)
   change whole p (a x) (v.named (label f)).pivot=_
   rw [original p v.shell (a x) _ member,v.exactFaces _ member,name];rfl
 rw [←equal];exact (coordinates pivot inj).comp ((whole_law p v.shell).comp h)
#print axioms arcs_product
#print axioms genuine_faces
end LQG.Kinematics.Graph.ManifoldAL.FaceLaw

import LQG.Kinematics.AnalyticMeshShrinkingWilsonHaar
import LQG.Kinematics.AnalyticMeshManifoldRealCylEmbedding
import Mathlib.Probability.BorelCantelli
/-! Explicit regular real analytic triangles in Euclidean three-space,
including their true matrix Haar joint distribution in the continuum AL
measure. Opposite or duplicate radii are never counted as fresh loops. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.Tiny
open Set MeasureTheory Filter
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ShrinkingLoops
open LQG.Kinematics.AnalyticMesh.ManifoldReal
open LQG.Kinematics.Polymer.Tetra (V)
open GeneralAnalyticAL (cube tupleQuat transported toMove)
open WilsonMatrix.HiddenLink (quaternion spin_mul)
open ArcMarginals (readTuple tuple_injective codedTuple)
attribute [local instance] Classical.decEq
local instance: Fintype Side where
 elems:={.first,.diagonal,.last}
 complete a:=by cases a <;> decide
def coord (v:V ℝ):Three:=(v.x,v.y,v.z)
def path (r:ℝ)(s:Side)(t:ℝ):Three:=coord (point r s t)
def affineArc {r:ℝ}(rp:0<r)(s:Side):Arc Three where
 path:=path r s
 continuous:=by cases s <;> unfold path coord point <;> fun_prop
 embedded:=by
   intro t u h k eq
   exact embedding_side rp s t u h k (congrArg vOf eq)
 ordinary:=by
   intro t _
   change RealEdges.germ (point r s) t ∧ regular (RealEdges.velocity (point r s) t)
   constructor
   · cases s <;> unfold RealEdges.germ <;> dsimp only [point] <;> exact ⟨by fun_prop,by fun_prop,by fun_prop⟩
   · cases s <;> simp [RealEdges.velocity,point,regular,rp.ne']
def loop (r:ℝ)(rp:0<r)(A:Arc Three→SU2):SU2:=(A (affineArc rp .first)*A (affineArc rp .diagonal))*A (affineArc rp .last)
theorem loop_meas {r:ℝ}(rp:0<r):Measurable (loop r rp):=((measurable_pi_apply _).mul (measurable_pi_apply _)).mul (measurable_pi_apply _)
abbrev Radii (I:Type):= I→ℝ
def arcAt {I:Type}(r:Radii I)(pos:∀i,0<r i)(p:I×Side):Arc Three:=affineArc (pos p.1) p.2
theorem apart {I:Type}(r:Radii I)(pos:∀i,0<r i)(inj:Function.Injective r){a b:I×Side}(d:a≠b):
 AtlasGeom.endpointOnly (arcAt r pos a).edge (arcAt r pos b).edge:=by
 intro t u _ _ eq;exact word_separation r pos inj d t u (congrArg vOf eq)
theorem finite_sample {I:Type}[Fintype I](r:Radii I)(pos:∀i,0<r i)(inj:Function.Injective r)
 (ps:List I)(h:ps.Nodup):MeasurePreserving (fun A=>readTuple (fun i=>loop (r i) (pos i) A) ps) law (cube ps.length).law:=by
 let J:Finset (Arc Three):=Finset.univ.image (arcAt r pos)
 let e:=fun p:I×Side=>(⟨arcAt r pos p,Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩⟩:J)
 let z:=fun A:Arc Three→SU2=>readTuple (fun p:I×Side=>A (e p).val) (sideBank I ps)
 have sep:(sideBank I ps).Pairwise (fun p q=>AtlasGeom.endpointOnly (e p).val.edge (e q).val.edge):=(names_distinct ps h).imp (fun ne=>apart r pos inj ne)
 have m:=SpatialPW.actual_samples J e (sideBank I ps) sep
 let u:=(toMove (combine ps)).project
 have eq:u∘z=(fun A=>readTuple (fun i=>loop (r i) (pos i) A) ps):=by
   funext A;apply tuple_injective;rw [Function.comp_apply,transported];change HaarCircuit.run _ (tupleQuat _ (readTuple _ _))=_
   rw [codedTuple,all_cycles,codedTuple];apply HaarCircuit.pack_on;intro i _
   change (quaternion _*quaternion _)*quaternion _=quaternion ((_ * _) * _);rw [spin_mul,spin_mul]
 rw [←eq];exact (toMove (combine ps)).preserves.comp m
def box {I:Type}(s:I→Set SU2):(ps:List I)→Set (cube ps.length).Config
 | []=>univ | a::ps=>s a ×ˢ box s ps
theorem box_meas {I:Type}(s:I→Set SU2)(ps:List I)(h:∀i∈ps,MeasurableSet (s i)):MeasurableSet (box s ps):=by
 induction ps with
 | nil=>exact MeasurableSet.univ
 | cons a ps ih=>exact (h a List.mem_cons_self).prod (ih (fun i m=>h i (List.mem_cons_of_mem _ m)))
theorem read_box {I:Type}(s:I→Set SU2)(ps:List I)(x:I→SU2):readTuple x ps∈box s ps ↔ ∀i∈ps,x i∈s i:=by
 induction ps with
 | nil=>simp [box]
 | cons a ps ih=>simpa only [box,readTuple,Set.mem_prod,ih,List.forall_mem_cons]
theorem box_measure {I:Type}(s:I→Set SU2)(ps:List I):((cube ps.length).law) (box s ps)=(ps.map (fun i=>H (s i))).prod:=by
 induction ps with
 | nil=>simp [box]
 | cons a ps ih=>change (H.prod (cube ps.length).law) (s a ×ˢ box s ps)=_;rw [Measure.prod_prod,ih];rfl
theorem rectangles {I:Type}(r:Radii I)(pos:∀i,0<r i)(inj:Function.Injective r)(F:Finset I)(S:I→Set SU2)(m:∀i∈F,MeasurableSet (S i)):
 law (⋂i∈F,(loop (r i) (pos i))⁻¹' (S i))=∏i∈F,H (S i):=by
 let ps:=(Finset.univ:Finset F).toList
 let U:=fun i:F=>S i
 have joint:=finite_sample (fun i:F=>r i) (fun i=>pos i) (fun x y h=>Subtype.ext (inj h)) ps (Finset.nodup_toList _)
 have reads:(⋂i∈F,(loop (r i) (pos i))⁻¹' (S i))=(fun A=>readTuple (fun i:F=>loop (r i) (pos i) A) ps)⁻¹' box U ps:=by
   ext A;rw [Set.mem_preimage,read_box];simp [ps,U]
 rw [reads,joint.measure_preimage (box_meas U ps (fun i _=>m _ i.property)).nullMeasurableSet,box_measure,Finset.prod_map_toList]
 exact Finset.prod_subtype F (by simp) (fun i=>H (S i)) |>.symm
theorem marginal {I:Type}(r:Radii I)(pos:∀i,0<r i)(inj:Function.Injective r)(i:I):MeasurePreserving (loop (r i) (pos i)) law H:=by
 refine ⟨loop_meas _,?_⟩;ext B mb;rw [Measure.map_apply (loop_meas _) mb]
 simpa using rectangles r pos inj {i} (fun _=>B) (fun _ _=>mb)
theorem independent {I:Type}(r:Radii I)(pos:∀i,0<r i)(inj:Function.Injective r):
 ProbabilityTheory.iIndepFun (fun i=>loop (r i) (pos i)) law:=by
 apply ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
 intro S V hm;rw [rectangles r pos inj S V hm];apply Finset.prod_congr rfl;intro i h
 exact ((marginal r pos inj i).measure_preimage (hm i h).nullMeasurableSet).symm
#print axioms finite_sample
#print axioms rectangles
#print axioms independent
end LQG.Kinematics.Graph.ManifoldAL.Tiny

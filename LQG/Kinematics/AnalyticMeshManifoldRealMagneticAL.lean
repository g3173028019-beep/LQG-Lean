import LQG.Kinematics.AnalyticMeshManifoldMagneticWords
import LQG.Kinematics.AnalyticMeshManifoldRealGaussProjector
import LQG.Kinematics.PeterWeylGraph
/-! Pinned source. Every manifold AL cylinder on possibly overlapping
queries is represented by an honest cylinder on independent, geometrically
realised subarcs. Hence magnetic Peter--Weyl products on honest embedded
arcs already form a total family; a global basis for all embeddings or an
uncountable intersection of measure-one groupoid identities is not used. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.SpatialPW
open Set MeasureTheory
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open GlobalWilson (packed)
open GeneralAnalyticAL (cube tupleQuat quat_one quat_injective)
open WilsonMatrix.HiddenLink (quaternion quaternion_inv spin_mul)
open AtlasGeom.Magnetic (Slot subarcWord)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option backward.isDefEq.respectTransparency false
variable {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace Three M]
abbrev Links (J:Finset (Arc M)):=Slot (mesh J)
instance finiteLinks (J:Finset (Arc M)):Fintype (Links J):=Fintype.ofFinset (AtlasGeom.basisOf (mesh J)).toFinset (by simp)
def physical (J:Finset (Arc M))(a:Links J):Arc M:=
 let e:=ArcMarginals.original J ⟨a.val.edge,a.val.present⟩
 e.val.sub a.val.atom.begin0 a.val.atom.direction a.val.atom.end1
theorem physical_native (J:Finset (Arc M))(a:Links J):(physical J a).edge=a.val.subEdge:=by
 have eq:=congrArg AtlasGeom.Edge.path (ArcMarginals.represents J ⟨a.val.edge,a.val.present⟩)
 suffices h:(physical J a).edge.path=a.val.subEdge.path by
    generalize (physical J a).edge=u, a.val.subEdge=v at h ⊢
    cases u;cases v;cases h;rfl
 exact congrArg (fun p:ℝ→M=>p∘aff a.val.atom.lo a.val.atom.hi) eq
theorem key_separates (J:Finset (Arc M)){a b:Links J}(e:a.val.key=b.val.key):a=b:=by
 have nd:=AtlasGeom.distinguished (mesh J)
 exact Subtype.ext (List.inj_on_of_nodup_map nd a.property b.property e)
theorem apart (J:Finset (Arc M)){a b:Links J}(ne:a≠b):AtlasGeom.endpointOnly (physical J a).edge (physical J b).edge:=by
 rw [physical_native,physical_native]
 exact a.val.subedge_apart b.val (fun h=>ne (key_separates J h))
def enlarged (J:Finset (Arc M)):Finset (Arc M):=J∪Finset.univ.image (physical J)
def old (J:Finset (Arc M))(a:J):enlarged J:=⟨a.val,Finset.mem_union_left _ a.property⟩
def link (J:Finset (Arc M))(a:Links J):enlarged J:=⟨physical J a,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)⟩
def project (J:Finset (Arc M))(a:Links J→SU2)(i:J):SU2:=travel a (subarcWord (mesh J) ⟨i.val.edge,includes J i⟩)
theorem travel_cont {I:Type}(w:Route I):Continuous (fun z:I→SU2=>travel z w):=by
 induction w with
 | nil=>exact continuous_const
 | cons p ps ih=>rcases p with ⟨i,b⟩;cases b <;>
    simp only [travel,List.map_cons,List.prod_cons,Bool.false_eq_true,if_false,if_true] at ih ⊢ <;>
    first | exact (continuous_apply i).inv.mul ih | exact (continuous_apply i).mul ih
theorem travel_code {I:Type}(w:Route I)(z:I→SU2):quaternion (travel z w)=evalWord (quaternion∘z) w:=by
 induction w with
 | nil=>exact quat_one
 | cons p ps ih=>rcases p with ⟨i,b⟩;cases b <;>
    simp only [travel,List.map_cons,List.prod_cons,Bool.false_eq_true,if_false,if_true,spin_mul,quaternion_inv,evalWord,foldWord,signed] at ih ⊢ <;> rw [ih] <;> rfl
theorem project_cont (J:Finset (Arc M)):Continuous (project J):=continuous_pi (fun i=>travel_cont _)
def gather (J:Finset (Arc M))(A:enlarged J→SU2):Links J→SU2:=fun a=>A (link J a)
def gathered (J:Finset (Arc M))(f:C(Links J→SU2,ℂ)):C(enlarged J→SU2,ℂ):=
 f.comp ⟨gather J,continuous_pi fun a=>continuous_apply (link J a)⟩
theorem finite_recovery (J:Finset (Arc M)):∀ᵐ A ∂law,∀i:J,A i.val=project J (fun a=>A (physical J a)) i:=by
 apply ae_all_iff.mpr;intro i
 let I:=enlarged J
 let test:Set (I→SU2):={a|a (old J i)=project J (gather J a) i}
 have hG:Continuous (gather J):=continuous_pi (fun a=>continuous_apply (link J a))
 have meas:MeasurableSet test:=measurableSet_eq_fun (measurable_pi_apply _) (((continuous_apply i).comp ((project_cont J).comp hG)).measurable)
 apply (atlas (M:=M)).finite_relation (S:=test) meas
 intro x;change (chart I).observe x (old J i)=project J (gather J ((chart I).observe x)) i
 apply quat_injective;rw [evaluated_chart,project,travel_code]
 let fill:∀c∈AtlasGeom.basisOf (mesh J),c.subEdge∈edges I:=by
    intro c h;rw [←physical_native J (⟨c,h⟩:Links J)];exact includes I (link J ⟨c,h⟩)
 have hold:=AtlasGeom.Magnetic.holds_at_refinement RealEdges.real_complete (mesh J) (mesh I) (charted I.toList)
   (extends_edges (show J⊆I from Finset.subset_union_left)) fill ⟨i.val.edge,includes J i⟩ (tupleQuat _ x)
 have bank:quaternion∘gather J ((chart I).observe x)=(fun a:Links J=>AtlasGeom.query (mesh I) (tupleQuat _ x) a.val.subEdge (fill _ a.property)):=by
   funext a;change quaternion ((chart I).observe x (link J a))=_
   rw [evaluated_chart,show (link J a).val.edge=a.val.subEdge from physical_native J a]
 rw [bank];exact hold.symm
theorem same_packet (J:Finset (Arc M))(f:C(J→SU2,ℂ)):ArcMarginals.packet J f=
 ArcMarginals.packet (enlarged J) (gathered J (f.comp ⟨project J,project_cont J⟩)):=by
 apply Lp.ext;filter_upwards [GlobalWilson.represents J f,GlobalWilson.represents (enlarged J) (gathered J (f.comp ⟨project J,project_cont J⟩)),finite_recovery J] with x h k eq
 exact h.trans ((congrArg f (funext eq)).trans k.symm)
def wave (J:Finset (Arc M))(s:Links J→Spin.Label):Gauss.Hilbert M:=
 ArcMarginals.packet (enlarged J) (gathered J (Spin.PW.graphCoefficient (Links J) s))
def modes:Submodule ℂ (Gauss.Hilbert M):=Submodule.span ℂ {x|∃(J:Finset (Arc M)) s,wave J s=x}
theorem magnetic_total:(modes (M:=M)).topologicalClosure=⊤:=by
 apply top_unique;rw [←ArcMarginals.total]
 apply closure_minimal _ modes.isClosed_topologicalClosure
 apply Submodule.span_le.mpr;rintro _ ⟨J,f,rfl⟩;rw [same_packet]
 let C:= (packed (enlarged J)).comp (ContinuousMap.compCLM ℂ ℂ ⟨gather J,continuous_pi (fun a=>continuous_apply (link J a))⟩)
 have h:Spin.PW.graphSpan (Links J)≤modes.comap C.toLinearMap:=by
   apply Submodule.span_le.mpr;rintro _ ⟨s,rfl⟩;exact Submodule.subset_span ⟨J,s,rfl⟩
 exact C.continuous.map_mem_closure (Spin.PW.graph_uniform_total (Links J) (f.comp ⟨project J,project_cont J⟩)) h
#print axioms finite_recovery
#print axioms magnetic_total
end LQG.Kinematics.Graph.ManifoldAL.SpatialPW

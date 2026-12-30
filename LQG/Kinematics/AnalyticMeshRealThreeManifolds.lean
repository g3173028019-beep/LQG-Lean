import LQG.Kinematics.AnalyticMeshManifoldGraph
import LQG.Kinematics.AnalyticMeshRealAnalyticEdges
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.Separation.Hausdorff
/-! Pinned-Mathlib source: true topological chart maps on any Hausdorff
3-manifold modeled on ℝ×ℝ×ℝ (no ambient Euclidean embedding).
Edges are analytic/immersed in the ordinary selected coordinate around
each physical parameter, including across the two endpoints. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.ManifoldReal
open Filter Set
open scoped Topology
open AtlasGeom RealEdges
open LQG.Kinematics.Polymer.Tetra
abbrev Three:=ℝ×(ℝ×ℝ)
variable {M:Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Three M]
def ambient (M:Type)[TopologicalSpace M][T2Space M]:Space M where
 hood p U:={x|U x}∈𝓝 p
 hausdorff p q ne:=by
   obtain ⟨U,V,up,vq,sep⟩:=t2_separation_nhds ne
   exact ⟨U,V,up,vq,fun x a b=>Set.disjoint_left.mp sep a b⟩
def vOf (w:Three):V ℝ:=⟨w.1,w.2.1,w.2.2⟩
theorem vOf_inj:Function.Injective vOf:=by
 intro u w eq;exact Prod.ext (congrArg V.x eq) (Prod.ext (congrArg V.y eq) (congrArg V.z eq))
def realChart (p:M):LocalMap (ambient M) p (V ℝ) where
 domain:= (chartAt Three p).source
 openHere:=(chartAt Three p).open_source.mem_nhds (mem_chart_source Three p)
 coord:=vOf∘chartAt Three p
 faithful:=fun _ _ h k eq=>(chartAt Three p).injOn h k (vOf_inj eq)
structure Arc (M:Type)[TopologicalSpace M][T2Space M][ChartedSpace Three M] where
 path:ℝ→M
 continuous:Continuous path
 embedded:embedding path
 ordinary:∀t,segment t→let f:=(realChart (path t)).coord ∘ path;germ f t ∧ regular (velocity f t)
private theorem dist_around {e s t:ℝ}(n:near e s t):dist t s<e:=by
 rw [Real.dist_eq,abs_lt];obtain ⟨h,k⟩:=n;constructor <;> linarith
def Arc.edge (e:Arc M):AtlasGeom.Edge (ambient M) ℝ where
 path:=e.path
 embedded:=e.embedded
 continuous:=by
   intro t U hu
   have near:∀ᶠ s in 𝓝 t,U (e.path s):=e.continuous.continuousAt.preimage_mem_nhds hu
   obtain ⟨r,rp,k⟩:=Metric.eventually_nhds_iff.mp near
   exact ⟨r,rp,fun s h=>k (dist_around h)⟩
theorem charted (es:List (Arc M)):coordinated (es.map Arc.edge):=by
 intro f hf g hg t s it isg same
 obtain ⟨F,_,rfl⟩:=List.mem_map.mp hf;obtain ⟨G,_,rfl⟩:=List.mem_map.mp hg
 let C:=realChart (F.path t)
 have valid:=F.ordinary t it
 have validG:=G.ordinary s isg
 have meet:F.path t=G.path s:=same
 rw [←meet] at validG
 exact ⟨C,incident_germ (C.coord∘F.path) (C.coord∘G.path) t s (congrArg C.coord meet) valid.1 validG.1 valid.2 validG.2⟩
theorem physical_joint_graph (es:List (Arc M))(marked:List M):
 ∃G:AtlasGeom.Graph (es.map Arc.edge),∀x∈marked,x∈G.marks:=
 joint_graph real_complete (es.map Arc.edge) (charted es) marked
#print axioms physical_joint_graph
end LQG.Kinematics.AnalyticMesh.ManifoldReal

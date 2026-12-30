import LQG.Kinematics.AnalyticMeshManifoldAreaCommutant
import LQG.Kinematics.AnalyticMeshRealThreeManifolds
import LQG.Kinematics.AnalyticMeshActualSmoothPulses
/-! Pinned Mathlib integration source. A private cut may be restricted
to an honest open coordinate square in a cooriented plane and its SU(2)
field is the exponential of a compactly supported smooth Lie-algebra
chart profile. No analytic bump or globally extended chart map. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.ManifoldReal
open Set Filter AtlasGeom RealEdges
open scoped Topology
open LQG.Kinematics.Polymer.Tetra
open LQG.Kinematics.Graph.GeneralAnalyticAL LQG.Kinematics.Graph
open LQG.Kinematics.Graph.SpinAxis WilsonMatrix WilsonMatrix.HiddenLink
variable {M:Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Three M]
def topHoods: HoodOps (ambient M) where
 whole _:=Filter.univ_mem
 meet _ _ _:=Filter.inter_mem
 larger _ _ _ h inc:=Filter.mem_of_superset h inc
 here _ _:=mem_of_mem_nhds
theorem Arc.regular_in_chart (e:Arc M)(t:ℝ)(it:segment t):
 regularPathAt ((realChart (e.path t)).coord∘e.path) t:=by
 obtain ⟨⟨dx,dy,dz⟩,reg⟩:=e.ordinary t it
 rcases reg with x|y|z
 · exact ⟨.x,_,x,true_difference_limit dx.hasStrictDerivAt.hasDerivAt⟩
 · exact ⟨.y,_,y,true_difference_limit dy.hasStrictDerivAt.hasDerivAt⟩
 · exact ⟨.z,_,z,true_difference_limit dz.hasStrictDerivAt.hasDerivAt⟩
def chartRegion (p:M)(r:ℝ):Set M:=(chartAt Three p).source ∩ (chartAt Three p) ⁻¹' Metric.ball ((chartAt Three p) p) r
def chartCut (p:M)(r:ℝ)(i:Axis3)(u:Bool):M→Prop:=fun x=>
 x∈chartRegion p r ∧ orientedLevel i u ((realChart p).coord p) ((realChart p).coord x)=0
theorem basis_ball (p:M)(U:Set M)(h:U∈𝓝 p):
 ∃r:ℝ,0<r ∧ chartRegion p r∈𝓝 p ∧ chartRegion p r⊆U:=
 by
 let e:=chartAt Three p
 have hs:p∈e.source:=mem_chart_source Three p
 have ht:e p∈e.target:=e.map_source hs
 have hu:U∈𝓝 (e.symm (e p)):=by rwa [e.left_inv hs]
 have hy:e.target ∩ e.symm ⁻¹' U∈𝓝 (e p):=Filter.inter_mem (e.open_target.mem_nhds ht) ((e.continuousAt_symm ht).preimage_mem_nhds hu)
 obtain ⟨r,rp,sub⟩:=Metric.mem_nhds_iff.mp hy
 refine ⟨r,rp,Filter.inter_mem (e.open_source.mem_nhds hs) ((e.continuousAt hs).preimage_mem_nhds (Metric.ball_mem_nhds _ rp)),?_⟩
 intro x hx;have v:= (sub hx.2).2;simpa only [Set.mem_preimage,e.left_inv hx.1] using v
def realPatches:Patches (ambient M) ℝ where
 admits s:=∃p:M,∃r:ℝ,∃i:Axis3,∃u:Bool,0<r ∧ s=chartCut p r i u
 chart {x} C:=C=realChart x
 localCut {es} {D} {a} {t} d eq:=by
   let p:=a.edge.path t
   obtain ⟨r,rp,near,sub⟩:=basis_ball p {x|d.region x} d.around
   let k:=d.shrink topHoods (fun x=>x∈chartRegion p r) near
   refine ⟨k,rfl,fun _ h=>⟨h.1.1,h.2⟩,p,r,d.axis,d.up,rp,?_⟩
   funext x;apply propext
   change ((d.region x ∧ x∈chartRegion p r) ∧ d.level x=0) ↔ x∈chartRegion p r ∧ orientedLevel d.axis d.up ((realChart p).coord p) ((realChart p).coord x)=0
   have v:d.level x=orientedLevel d.axis d.up ((realChart p).coord p) ((realChart p).coord x):=by unfold Disk.level;rw [eq]
   rw [v];exact ⟨fun h=>⟨h.1.2,h.2⟩,fun h=>⟨⟨sub h.1,h.1⟩,h.2⟩⟩
structure LieProfile (p:M) where
 axis:Direction
 profile:Three→ℝ
 smooth:ContDiff ℝ (⊤:ℕ∞) profile
 compact:HasCompactSupport profile
 support:tsupport profile ⊆ (chartAt Three p).target
def LieProfile.K {p:M}(f:LieProfile p)(x:M):QSpin:=by
 classical
 exact if x∈(chartAt Three p).source then quaternion (curve f.axis (f.profile ((chartAt Three p) x))) else 1
theorem chart_bump (p:M)(U:Set M)(near:U∈𝓝 p)(k:QSpin):
 ∃f:LieProfile p,f.K p=k ∧ ∀x∉U,f.K x=1:=by
 classical
 let e:=chartAt Three p
 have hs:p∈e.source:=mem_chart_source Three p
 have ht:e p∈e.target:=e.map_source hs
 have hp:U∈𝓝 (e.symm (e p)):=by rwa [e.left_inv hs]
 have A:e.target ∩ e.symm ⁻¹' U∈𝓝 (e p):=Filter.inter_mem (e.open_target.mem_nhds ht) ((e.continuousAt_symm ht).preimage_mem_nhds hp)
 obtain ⟨axis,θ,eq⟩:=LQG.Geometry.AxisSurjective.exists_axis_curve (fromUnit k.val k.property)
 obtain ⟨f,cut,comp,smo,_,one⟩:=exists_contDiff_tsupport_subset (n:=⊤) A
 have reduce:tsupport (fun y:Three=>θ*f y)⊆tsupport f:=by
   apply closure_mono;intro y mem;change θ*f y≠0 at mem;intro bad;exact mem (by rw [bad,mul_zero])
 let X:LieProfile p:=⟨axis,fun y=>θ*f y,contDiff_const.mul smo,comp.mul_left (f:=fun _=>θ),fun _ h=>(cut (reduce h)).1⟩
 refine ⟨X,?_,?_⟩
 · simp only [LieProfile.K,if_pos hs,X,one,mul_one,←eq];exact Subtype.ext (fromUnit_code ..)
 · intro x outside;by_cases orig:x∈e.source
   · have q:e x∉tsupport f:=fun h=>outside (by simpa only [Set.mem_preimage,e.left_inv orig] using (cut h).2)
     simp only [LieProfile.K,if_pos orig,X,image_eq_zero_of_notMem_tsupport q,mul_zero,curve_zero,quat_one]
   · simp only [LieProfile.K,if_neg orig]
#print axioms realPatches
#print axioms chart_bump
end LQG.Kinematics.AnalyticMesh.ManifoldReal


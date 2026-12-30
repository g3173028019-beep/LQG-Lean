import LQG.Kinematics.AnalyticMeshManifoldMagneticPuncture
import LQG.Kinematics.AnalyticMeshManifoldRealAreaHilbert
import LQG.Kinematics.AnalyticMeshManifoldRealCylEmbedding
/-! Weak private-area tests on the actual manifold AL Hilbert space.
Each test is a vector computed by the *true finite graph operator*
on a physical subarc; a self-adjoint realization for arbitrary global
vertex cuts is not an input. Only the vacuum survives all such tests. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldAL.SpatialPW
open Set MeasureTheory PL
open scoped InnerProductSpace
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.ManifoldReal
open AtlasGeom (casimirArea)
attribute [local instance] Classical.propDecidable Classical.decEq
set_option backward.isDefEq.respectTransparency false
variable {M:Type}[TopologicalSpace M][T2Space M][ChartedSpace Three M]
def omega:Gauss.Hilbert M:=Lp.const 2 law 1
def spin0:Spin.Label:=⟨0,0,0⟩
theorem zero_wave (J:Finset (Arc M))(s:Links J→Spin.Label)(all:∀a,(s a).twiceJ=0):wave J s=omega:=by
 apply Lp.ext
 filter_upwards [GlobalWilson.represents (enlarged J) (gathered J (Spin.PW.graphCoefficient (Links J) s)),Lp.coeFn_const 2 law (1:ℂ)] with A left right
 refine left.trans (Eq.trans ?_ right.symm)
 change (∏a,Spin.coefficient (s a) (A (physical J a)))=1
 exact Finset.prod_eq_one fun a _=>Surface.scalar_spin_zero _ (all a) _
theorem zero_column (J:Finset (Arc M))(s:Links J→Spin.Label)(active:∃a,(s a).twiceJ≠0):inner ℂ (wave J s) omega=0:=by
 let s₀:Links J→Spin.Label:=fun _=>spin0
 have oth:s₀≠s:=by rintro eq;obtain ⟨a,h⟩:=active;exact h (congrArg Spin.Label.twiceJ (congrFun eq a).symm)
 rw [←zero_wave J s₀ (fun _=>rfl),as_graph_wave,as_graph_wave,(graphInc J).inner_map_map,Spin.PW.unscaled_inner,if_neg oth]
theorem norm_vac:inner ℂ (omega (M:=M)) omega=1:=by
 let J:Finset (Arc M):=∅;let s:Links J→Spin.Label:=fun _=>spin0
 rw [←zero_wave J s (fun _=>rfl),as_graph_wave,(graphInc J).inner_map_map,Spin.PW.unscaled_inner];simp [s,spin0]
def localRead {J:Finset (Arc M)}(s:Links J→Spin.Label){a:Links J}{t:ℝ}(d:AtlasGeom.Disk a.val t):ℝ:=
 d.punctureArea (casimirArea RealEdges.real_complete) (AtlasGeom.Magnetic.spinColor (fun i=>(s i).twiceJ))
theorem local_value {J:Finset (Arc M)}(s:Links J→Spin.Label){a:Links J}{t:ℝ}(d:AtlasGeom.Disk a.val t)
 (inside:openRange a.val.atom.lo a.val.atom.hi t):localRead s d=Real.sqrt (Spin.Area.rad (s a).twiceJ):=by
 rw [localRead,d.eigenvalue topHoods inside,AtlasGeom.Magnetic.spin_at,real_spectrum]
theorem actual_quantum_test (J:Finset (Arc M))(s:Links J→Spin.Label)(a:Links J)(t:ℝ)(d:AtlasGeom.Disk a.val t)
 (inside:openRange a.val.atom.lo a.val.atom.hi t):
 ∃h:Spin.PW.state (Links J) s∈(Spin.Area.observable {a} 1).domain,
 graphInc J ((Spin.Area.observable {a} 1) ⟨Spin.PW.state (Links J) s,h⟩)=
 (Spin.PW.scale (Links J) s)*((localRead s d:ℝ):ℂ) • wave J s:=by
 obtain ⟨h,act⟩:=quantum_singleton a s;refine ⟨h,?_⟩
 rw [act,real_spectrum,local_value s d inside,Spin.PW.state,map_smul,map_smul,←as_graph_wave,smul_smul,mul_comm]
def weakZero (ψ:Gauss.Hilbert M):Prop:=∀(J:Finset (Arc M))(s:Links J→Spin.Label)(a:Links J)(t:ℝ)(d:AtlasGeom.Disk a.val t),
 openRange a.val.atom.lo a.val.atom.hi t→realPatches.admits d.surface→inner ℂ (((localRead s d:ℝ):ℂ) • wave J s) ψ=0
theorem private_test (J:Finset (Arc M))(s:Links J→Spin.Label)(a:Links J)(nz:(s a).twiceJ≠0):
 ∃t:ℝ,∃d:AtlasGeom.Disk a.val t,openRange a.val.atom.lo a.val.atom.hi t ∧ realPatches.admits d.surface ∧ 0<localRead s d:=by
 let j:=fun i:Links J=>(s i).twiceJ
 have reg:∀t,openRange a.val.atom.lo a.val.atom.hi t→∃C:AtlasGeom.LocalMap (ambient M) (a.val.edge.path t) _,realPatches.chart C ∧ AtlasGeom.regularPathAt (C.coord∘a.val.edge.path) t:=by
   intro t it;refine ⟨realChart _,rfl,?_⟩
   have inside:=on_segment a.val.atom (closed_of_open it)
   obtain ⟨e,_,eq⟩:=List.mem_map.mp a.val.present;rw [←eq];exact e.regular_in_chart t inside
 obtain ⟨t,d,inside,adm,_,_,pos⟩:=AtlasGeom.Magnetic.actual_cut topHoods RealEdges.real_complete realPatches j a nz reg
 exact ⟨t,d,inside,adm,pos⟩
theorem weak_only (ψ:Gauss.Hilbert M)(zero:weakZero ψ):ψ=inner ℂ omega ψ • omega:=by
 have dens:Dense (modes (M:=M):Set (Gauss.Hilbert M)):=by rw [dense_iff_closure_eq];change ((modes (M:=M)).topologicalClosure:Set (Gauss.Hilbert M))=Set.univ;rw [magnetic_total];rfl
 apply dens.eq_of_inner_right ℂ;intro v hv
 induction hv using Submodule.span_induction with
 | mem w h=>
   obtain ⟨J,s,rfl⟩:=h
   by_cases all:∀a,(s a).twiceJ=0
   · rw [zero_wave J s all,inner_smul_right,norm_vac,mul_one]
   · obtain ⟨a,an⟩:=not_forall.mp all
     obtain ⟨t,d,ins,ad,r⟩:=private_test J s a an
     have z:=zero J s a t d ins ad;rw [inner_smul_left] at z
     have r':((localRead s d:ℝ):ℂ)≠0:=by exact_mod_cast r.ne'
     have v':inner ℂ (wave J s) ψ=0:=(mul_eq_zero.mp z).resolve_left (star_ne_zero.mpr r')
     rw [v',inner_smul_right,zero_column J s ⟨a,an⟩,mul_zero]
 | zero=>simp
 | add x y _ _ ix iy=>simp [inner_add_left,ix,iy]
 | smul k x _ ix=>simp [inner_smul_left,ix]
theorem all_vacua (c:ℂ):weakZero (c • (omega (M:=M))):=by
 intro J s a t d inner' _
 by_cases all:∀i,(s i).twiceJ=0
 · rw [local_value s d inner',all];simp [Spin.Area.rad]
 · obtain ⟨i,hi⟩:=not_forall.mp all;rw [inner_smul_left,inner_smul_right,zero_column J s ⟨i,hi⟩];simp
theorem weak_kernel (ψ:Gauss.Hilbert M):weakZero ψ ↔ ∃c:ℂ,ψ=c • omega:=
 ⟨fun h=>⟨_,weak_only ψ h⟩,fun ⟨c,h⟩=>h ▸ all_vacua c⟩
#print axioms actual_quantum_test
#print axioms private_test
#print axioms weak_kernel
end LQG.Kinematics.Graph.ManifoldAL.SpatialPW

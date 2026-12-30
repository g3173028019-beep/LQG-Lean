import LQG.Kinematics.AnalyticMeshManifoldRealPatches
import LQG.Kinematics.AnalyticMeshManifoldSplitHaar
import LQG.Kinematics.FluxSelectedPrivateHaar
/-! Pinned ordinary real SU(2) version of the split-vacuum test:
a Borel probability (no absolute continuity assumed) invariant under
all solitary two-sided flux amplitudes has two independent normalized
Haar components and an arbitrary untouched marginal. No extra Gauss
invariance, ergodicity, or chosen density. The incoming and inverse
outgoing coordinates express both transformations as right actions. -/
noncomputable section
namespace LQG.Kinematics.Graph.ManifoldSplitVacuum
open MeasureTheory MeasureTheory.Measure
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.AtlasGeom
open LQG.Kinematics.AnalyticMesh.ManifoldReal
open WilsonMatrix WilsonMatrix.HiddenLink SpinAxis GeneralAnalyticAL
theorem quat_inj:Function.Injective quaternion:=fun x y e=>
 (from_quaternion x).symm.trans ((congrArg (fun q:QSpin=>fromUnit q.val q.property) e).trans (from_quaternion y))
theorem all_matrix_commutators (q:SU2):∃a b:SU2,a⁻¹*b⁻¹*a*b=q:=by
 obtain ⟨u,v,ev⟩:=all_commutators RealEdges.real_complete (quaternion q)
 let a:=fromUnit u.val u.property
 let b:=fromUnit v.val v.property
 have ha:quaternion a=u:=Subtype.ext (fromUnit_code ..)
 have hb:quaternion b=v:=Subtype.ext (fromUnit_code ..)
 exact ⟨a,b,quat_inj (by simp only [spin_mul,quaternion_inv,ha,hb];exact ev)⟩
variable {S:Type*} [MeasurableSpace S]
abbrev State(S:Type*):=(SU2×SU2)×S
def move (k:SU2×SU2)(z:State S):State S:=(z.1*k,z.2)
theorem generated (ν:Measure (State S))(one:∀k:SU2,MeasurePreserving (move (k,k⁻¹)) ν ν):
 ∀k:SU2×SU2,MeasurePreserving (move k) ν ν:=by
 have mul (a b:SU2×SU2)(A:MeasurePreserving (move a) ν ν)(B:MeasurePreserving (move b) ν ν):MeasurePreserving (move (a*b)) ν ν:=by
   convert B.comp A using 1;funext z;apply Prod.ext;exact (mul_assoc ..).symm;rfl
 have oneSide (b:SU2):MeasurePreserving (move ((1:SU2),b)) ν ν:=by
   obtain ⟨u,v,e⟩:=all_matrix_commutators b
   have get:=mul _ _ (mul _ _ (one u) (one v)) (one (u*v)⁻¹)
   have eq:(u,u⁻¹)*(v,v⁻¹)*((u*v)⁻¹,((u*v)⁻¹)⁻¹)=((1:SU2),b):=by
     apply Prod.ext
     · change u*v*(u*v)⁻¹=1;exact mul_inv_cancel _
     · change u⁻¹*v⁻¹*((u*v)⁻¹)⁻¹=b;simpa only [inv_inv,mul_assoc] using e
   rwa [eq] at get
 rintro ⟨a,b⟩
 have v:=mul _ _ (one a) (oneSide (a*b))
 have eq:(a,a⁻¹)*(1,a*b)=(a,b):=by apply Prod.ext <;> simp
 rwa [eq] at v
/-- Coordinates are (L,U⁻¹). Inversion preserves normalized SU(2) Haar,
so the same law holds for (L,U). -/
theorem borel_split (ν:Measure (State S)) [IsProbabilityMeasure ν]
 (one:∀k:SU2,MeasurePreserving (move (k,k⁻¹)) ν ν):
 ν=(H.prod H).prod (ν.map Prod.snd):=
 PrivateHaar.relative_Haar (H.prod H) ν (generated ν one)
variable {M:Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Three M]
def smooth_at (p:M):(M→QSpin)→Prop:=fun K=>∃f:LieProfile p,K=f.K
theorem true_four {es:List (AtlasGeom.Edge (ambient M) ℝ)}{D:AtlasGeom.Graph es}{a:Cell D}{t:ℝ}
 (d:Disk a t)(G:PuncturedGraph a t)(inside:openRange a.atom.lo a.atom.hi t)(l r:SU2):
 ∃fs:List (M→QSpin),fs.length=4 ∧ (∀f∈fs,smooth_at (a.edge.path t) f) ∧ 
 Independent d G (quaternion l) (quaternion r) fs:=by
 apply four_admitted RealEdges.real_complete topHoods d G inside
 intro k;obtain ⟨f,atP,_⟩:=chart_bump (a.edge.path t) {x|d.region x} d.around k
 exact ⟨f.K,⟨f,rfl⟩,atP⟩
#print axioms borel_split
#print axioms true_four
end LQG.Kinematics.Graph.ManifoldSplitVacuum


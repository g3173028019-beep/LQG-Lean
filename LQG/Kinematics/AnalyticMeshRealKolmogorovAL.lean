import LQG.Kinematics.AnalyticMeshRealAnalyticEdges
import LQG.Kinematics.AnalyticMeshCylinderExpressions
import LQG.Kinematics.PathAtlasMeasure
import LQG.Kinematics.UnresolvedWilsonAffineHaarLaw
import Mathlib.Data.Finset.Dedup
/-! Transfer the constructive common-graph certificate to Mathlib's
actual Kolmogorov extension and normalized matrix SU(2). This adapter
requires pinned Mathlib. Its probability is on the cylinder/product
sigma algebra of path coordinates; an uncountable intersection of
almost-sure identities is NOT asserted to be measurable or of mass one. -/
noncomputable section
namespace LQG.Kinematics.Graph.GeneralAnalyticAL
open MeasureTheory Refine
open LQG.Kinematics.AnalyticMesh LQG.Kinematics.AnalyticMesh.HaarCircuit LQG.Kinematics.AnalyticMesh.RealEdges
open WilsonMatrix WilsonMatrix.HiddenLink
abbrev QSpin:=LQG.Kinematics.PetalOrientation.Spin ℝ
def cube:Nat→Refine.Block | 0=>.empty | n+1=>.pair .edge (cube n)
def tupleQuat:(n:Nat)→(cube n).Config→Tuple QSpin n
 | 0,_=>() | n+1,x=>(quaternion x.1,tupleQuat n x.2)
def toMove {a b:Nat}:Gate a b→Refine.Move (cube a) (cube b)
 | .id _=>.id _ | .drop _=>.empty _
 | .invert n=>.tensor .invert (.id (cube n))
 | .swap n=>.seq (.unassoc .edge .edge (cube n)) (.seq (.tensor (.swap .edge .edge) (.id (cube n))) (.assoc .edge .edge (cube n)))
 | .merge n=>.seq (.unassoc .edge .edge (cube n)) (.tensor .split (.id (cube n)))
 | .under p=>.tensor (.id .edge) (toMove p)
 | .chain p q=>.seq (toMove p) (toMove q)
def toWord {n:Nat}:Expr n→Refine.Word (cube n)
 | .one _=>.trivial _ | .head _=>.left .link | .tail w=>.right (toWord w)
 | .mul a b=>.mul (toWord a) (toWord b) | .inv a=>.inv (toWord a)
theorem quat_one:quaternion (1:SU2)=1:=by
 apply LQG.Kinematics.ClosedCarrier.cancelR (z:=quaternion (1:SU2))
 calc quaternion 1*quaternion 1=quaternion ((1:SU2)*1):=(spin_mul ..).symm
      _=1*quaternion (1:SU2):=by rw [one_mul,LQG.Kinematics.ClosedCarrier.Laws.unitL]
theorem quat_injective:Function.Injective quaternion:=by
 intro x y eq
 have h:=congrArg (fun q:QSpin=>fromUnit q.val q.property) eq
 simpa only [from_quaternion] using h
theorem transported {n m:Nat}(p:Gate n m)(x:(cube n).Config):
 tupleQuat m ((toMove p).project x)=run p (tupleQuat n x):=by
 induction p with
 | id n=>rfl
 | drop n=>rfl
 | invert n=>change (quaternion ((x.1)⁻¹),tupleQuat _ x.2)=((quaternion x.1)⁻¹,tupleQuat _ x.2);rw [quaternion_inv]
 | swap n=>rfl
 | merge n=>change (quaternion (x.1*x.2.1),tupleQuat _ x.2.2)=(quaternion x.1*quaternion x.2.1,tupleQuat _ x.2.2);rw [spin_mul]
 | under p ih=>change (quaternion x.1,tupleQuat _ ((toMove p).project x.2))=(quaternion x.1,run p (tupleQuat _ x.2));rw [ih]
 | chain p q a b=>change tupleQuat _ ((toMove q).project ((toMove p).project x))=run q (run p (tupleQuat _ x));rw [b,a]
theorem evaluated {n:Nat}(p:Expr n)(x:(cube n).Config):quaternion ((toWord p).eval x)=value p (tupleQuat n x):=by
 induction p with
 | one n=>exact quat_one
 | head n=>rfl
 | tail w ih=>exact ih x.2
 | mul a b i j=>change quaternion ((toWord a).eval x*(toWord b).eval x)=value a _*value b _;rw [spin_mul,i,j]
 | inv a i=>change quaternion (((toWord a).eval x)⁻¹)=(value a _)⁻¹;rw [quaternion_inv,i]
abbrev Path:=RealEdges.Edge
def asInput (p:Path):Input ℝ:=⟨p.path,p.embedded,p.continuous⟩
def paths (J:Finset Path):List (Input ℝ):=J.toList.map asInput
theorem allowed (J:Finset Path):compatible (paths J):=by
 intro a ha b hb;obtain ⟨x,_,rfl⟩:=List.mem_map.mp ha;obtain ⟨y,_,rfl⟩:=List.mem_map.mp hb;exact RealEdges.contacts x y
theorem member (J:Finset Path)(j:J):asInput j.val∈paths J:=List.mem_map.mpr ⟨j.val,Finset.mem_toList.mpr j.property,rfl⟩
theorem subset {I J:Finset Path}(sub:J⊆I):∀p∈paths J,p∈paths I:=by
 intro p h;obtain ⟨j,mem,rfl⟩:=List.mem_map.mp h;exact List.mem_map.mpr ⟨j,Finset.mem_toList.mpr (sub (Finset.mem_toList.mp mem)),rfl⟩
def native (J:Finset Path):LQG.Kinematics.AnalyticMesh.Chart (paths J):=
 Classical.choose (presentation RealEdges.real_complete (paths J) (allowed J) [])
def coordinateChart (J:Finset Path):Refine.Chart J where
 edges:=cube (dim (native J))
 path:=fun j=>toWord (queryExpr (native J) (asInput j.val) (member J j))
theorem actual_observe (J:Finset Path)(j:J)(x:(cube (dim (native J))).Config):
 quaternion ((coordinateChart J).observe x j)=observable (native J) (tupleQuat _ x) (asInput j.val) (member J j):=
 (evaluated (queryExpr (native J) _ _) x).trans (query_corr ..)
def atlas:Refine.Atlas Path where
 chart:=coordinateChart
 compatible:=by
   intro I J sub
   obtain ⟨n,l,r,w⟩:=concrete_agreement RealEdges.real_complete (native J) (native I) (subset sub) (allowed I)
   refine ⟨cube n,toMove l,toMove r,?_⟩
   intro x j;apply quat_injective
   rw [actual_observe,actual_observe,transported,transported];exact w (tupleQuat n x) (asInput j.val) (member J j)
def law:Measure (Path→SU2):=atlas.measure
instance probability:IsProbabilityMeasure law:=inferInstanceAs (IsProbabilityMeasure atlas.measure)
theorem finite_marginals (J:Finset Path):MeasurePreserving J.restrict law (coordinateChart J).law:=atlas.marginal J
theorem only (ν:Measure (Path→SU2))(h:∀J:Finset Path,ν.map J.restrict=(coordinateChart J).law):ν=law:=atlas.unique ν h
/-- Separate almost-sure relations for selected measurable events in any finite chart. -/
theorem fixed_relation {J:Finset Path}{s:Set (J→SU2)}(meas:MeasurableSet s)(all:∀x,(coordinateChart J).observe x∈s):
 ∀ᵐ F ∂law,(fun j:J=>F j.val)∈s:=atlas.finite_relation meas all
#print axioms finite_marginals
#print axioms only
end LQG.Kinematics.Graph.GeneralAnalyticAL

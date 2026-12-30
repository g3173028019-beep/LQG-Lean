import LQG.Kinematics.AnalyticMeshManifoldAreaVacuum
/-! Scalar-commutant criterion for bounded gauge-invariant kinematic
operators. The surface zero-space projections need not commute. Genuine
densely cyclic Wilson polynomials suffice: no countable exhaustion and
no density assertion about multiplying by spatial area operators. The
private cut is taken only in an admitted coordinate chart. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P I H W:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
structure HilbertDistance (H R:Type)[CommRing R][LE R] where
 d:H→H→R
 nn:∀x y,0≤d x y
 sep:∀x y,d x y=0→x=y
 rev:∀x y,d x y=d y x
 tri:∀x y z,d x z≤d x y+d y z
def boundedMap (D:HilbertDistance H R)(T:H→H):Prop:=∃k:R,0≤k ∧ ∀x y,D.d (T x) (T y)≤k*D.d x y
theorem equal_on_total {D:HilbertDistance H R}{X Y:H→H}(hx:boundedMap D X)(hy:boundedMap D Y)
 (pts:W→H)(approx:(x:H)→∀e:R,0<e→∃w,D.d x (pts w)<e)(equal:∀w,X (pts w)=Y (pts w)):
 X=Y:=by
 obtain ⟨a,ap,ax⟩:=hx;obtain ⟨b,bp,bx⟩:=hy
 funext x;apply D.sep;by_cases z:D.d (X x) (Y x)=0;exact z
 have pos:0<D.d (X x) (Y x):=by have n:=D.nn (X x) (Y x);grind
 let c:=a+b+1;have cp:0<c:=by dsimp [c];grind
 have ci:c*c⁻¹=1:=Field.mul_inv_cancel (by grind)
 let e:=D.d (X x) (Y x)*c⁻¹
 have ep:0<e:=OrderedRing.mul_pos pos (Field.IsOrdered.inv_pos_iff.mpr cp)
 have ec:e*c=D.d (X x) (Y x):=by dsimp [e];grind
 obtain ⟨w,small⟩:=approx x e ep;let y:=pts w
 have matchY:X y=Y y:=equal w
 have tri:=D.tri (X x) (X y) (Y x)
 rw [matchY,D.rev (Y y) (Y x)] at tri
 have tx:=ax x y;rw [matchY] at tx
 have ty:=bx x y
 have gain:=OrderedRing.mul_pos cp (show 0<e-D.d x y by grind)
 have n:=D.nn x y;dsimp [c] at ec gain;grind
variable {S:Space P}{A:Patches S R}{K:Modes I H R}{complete:orderComplete R}
structure ZeroObservables (law:SpatialArea A K complete) where
 apply:A.Some→H→H
 isZeroMode:∀s x,apply s x=x ↔ law.domainGraph s x K.origin
/-- W labels finite complex linear combinations of products of Wilson
traces, not necessarily a single loop trace. -/
structure WilsonCyclic (W:Type)(K:Modes I H R) where
 multiply:W→H→H
 scalar:∀w c x,multiply w (K.cscale c x)=K.cscale c (multiply w x)
 distance:HilbertDistance H R
 scaleBound:∀c,boundedMap distance (K.cscale c)
 total:∀x e,0<e→∃w,distance.d x (multiply w (K.mode K.vacuum))<e
theorem scalar_commutant (ops:HoodOps S)(law:SpatialArea A K complete)(Q:ZeroObservables law)(F:WilsonCyclic W K)
 (T:H→H)(bounded:boundedMap F.distance T)
 (respectQ:∀s x,T (Q.apply s x)=Q.apply s (T x))
 (respectW:∀w x,T (F.multiply w x)=F.multiply w (T x)):
 T=K.cscale (K.pair (K.mode K.vacuum) (T (K.mode K.vacuum))):=by
 let v:=K.mode K.vacuum
 have z:law.jointly (T v):=by
   intro s;apply (Q.isZeroMode s _).1
   rw [←respectQ,(Q.isZeroMode s v).2 (law.vacuum s)]
 have line:=law.vacuum_only ops (T v) z
 let c:=K.pair v (T v)
 have exactLine:T v=K.cscale c v:=line
 apply equal_on_total bounded (F.scaleBound c) (fun w=>F.multiply w v) F.total
 intro w;rw [respectW,exactLine,F.scalar]
#print axioms equal_on_total
#print axioms scalar_commutant
end LQG.Kinematics.AnalyticMesh.AtlasGeom


import LQG.Kinematics.ALActualPathGroupoid
import LQG.Kinematics.WilsonGraphFrame
/-! Quotient of two *actual* continuum generalized connections by
all vertex gauges: honest one-loop trace measurements at one base on
a connected path component separate the complete Gauss orbits, even
on singular strata. No almost-everywhere path substitution. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom.CompactConnection
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.ClosedCarrier LQG.Kinematics.ClosedCarrier.Laws
variable {P R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
 {S:Space P} {A B:Edge S R→Spin R}
def Wsame (a:Realizable A)(b:Realizable B)(o:P):Prop:=
 ∀l:Paths S R o o,(hol a l).val.tr=(hol b l).val.tr
def pathGauge (a:Realizable A)(b:Realizable B)(g:P→Spin R):Prop:=
 ∀p q (e:Paths S R p q),hol b e=g p*hol a e*(g q)⁻¹
theorem hol_join (a:Realizable A){p q r:P}(e:Paths S R p q)(f:Paths S R q r):
 hol a (compose e f)=hol a e*hol a f:=(functor_laws a e f).2.1
theorem hol_inverse (a:Realizable A){p q:P}(f:Paths S R p q):
 hol a (inverse f)=(hol a f)⁻¹:=(functor_laws a f (stationary q)).2.2
def rootCycle (o:P)(T:∀p,Paths S R o p){p q:P}(e:Paths S R p q):Paths S R o o:=
 compose (compose (T p) e) (inverse (T q))
theorem true_root_eval (a:Realizable A)(o:P)(T:∀p,Paths S R o p){p q:P}(e:Paths S R p q):
 hol a (rootCycle o T e)=hol a (T p)*hol a e*(hol a (T q))⁻¹:=by
 simp only [rootCycle,hol_join,hol_inverse]
theorem spin_val (x y:Spin R):(x*y).val=x.val.prod y.val:=rfl
theorem reads_join (a:Realizable A)(b:Realizable B)(o:P)(same:Wsame a b o):
 Small (fun l:Paths S R o o=>(hol a l).val) (fun l=>(hol b l).val):=by
 refine ⟨same,?_,?_⟩
 · intro e f
   have eq:=same (compose e f)
   simpa only [hol_join,spin_val] using eq
 · intro e f h
   have eq:=same (compose (compose e f) h)
   simpa only [hol_join,spin_val] using eq
/-- The single conjugator is extended to every spatial point by
the *same physical transports* that appear in the Wilson loops. -/
theorem root_suffices (a:Realizable A)(b:Realizable B)(o:P)(T:∀p,Paths S R o p)(k:Spin R)
 (base:∀l:Paths S R o o,hol b l=k*hol a l*k⁻¹):
 pathGauge a b (fun p=>(hol b (T p))⁻¹*k*hol a (T p)):=by
 intro p q e
 have anchored:=base (rootCycle o T e)
 rw [true_root_eval,true_root_eval] at anchored
 have z:=congrArg (fun t:Spin R=>(hol b (T p))⁻¹*t*hol b (T q)) anchored
 simpa only [assoc,inv_mul,inv_inv,inv_left,inverseL,unitR] using z
theorem global_wilson_orbit [Euclidean R](d:∀x y:R,2*x=2*y→x=y)
 (a:Realizable A)(b:Realizable B)(o:P)(reachable:∀p,Nonempty (Paths S R o p)):
 (∃g:P→Spin R,pathGauge a b g) ↔ Wsame a b o:=by
 constructor
 · rintro ⟨g,atAll⟩ l
   rw [atAll o o l]
   exact (Q.tr_conjugate (g o).val (hol a l).val (g o).property).symm
 · intro same
   obtain ⟨k,base⟩:=(Spin.residual d (fun l:Paths S R o o=>hol a l) (fun l=>hol b l)).2
     (reads_join a b o same)
   exact ⟨_,root_suffices a b o (fun p=>Classical.choice (reachable p)) k base⟩
theorem independent_base [Euclidean R](d:∀x y:R,2*x=2*y→x=y)
 (a:Realizable A)(b:Realizable B)(o p:P)(fromO:∀q,Nonempty (Paths S R o q))
 (fromP:∀q,Nonempty (Paths S R p q)):Wsame a b o ↔ Wsame a b p:=
 (global_wilson_orbit d a b o fromO).symm.trans (global_wilson_orbit d a b p fromP)
#print axioms global_wilson_orbit
#print axioms independent_base
end LQG.Kinematics.AnalyticMesh.AtlasGeom.CompactConnection

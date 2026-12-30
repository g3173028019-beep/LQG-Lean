import LQG.Kinematics.AnalyticMeshSU2Transport
/-! Surface-Weyl action on an actual adapted graph. Distinct
parametrizations have the same geometric side; reversing an atom
inverts its transformed holonomy. When two atoms meet on the level, the
exact inserted SU(2) factor distinguishes a true crossing, a tangency,
and an edge confined to the surface. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
attribute [local instance] Classical.propDecidable
inductive Side | above | below | on deriving DecidableEq
def side {f:R→V R}{m:List (V R)}(a:Atom f m)(H:V R→R):Side:=
 if ∀t,openRange a.lo a.hi t→0<H (f t) then .above else
 if ∀t,openRange a.lo a.hi t→H (f t)<0 then .below else .on
theorem surface_side {f:R→V R}{m:List (V R)}(a:Atom f m)(H:V R→R)(ok:surfaceAdapted f H a):
 match side a H with
 | .above=>∀t,openRange a.lo a.hi t→0<H (f t)
 | .below=>∀t,openRange a.lo a.hi t→H (f t)<0
 | .on=>∀t,closedRange a.lo a.hi t→H (f t)=0:=by
 by_cases p:∀t,openRange a.lo a.hi t→0<H (f t)
 · simpa only [side,if_pos p] using p
 · by_cases n:∀t,openRange a.lo a.hi t→H (f t)<0
   · simpa only [side,if_neg p,if_pos n] using n
   · simp only [side,if_neg p,if_neg n]
     exact ok.resolve_right (fun hn=>hn.elim p n)
theorem same_side {f g:R→V R}{m:List (V R)}(a:Atom f m)(b:Atom g m)(H:V R→R)(same:sameCarrier a b):
 side a H=side b H:=by
 have p:=common_inside_property a b same (fun x=>0<H x)
 have n:=common_inside_property a b same (fun x=>H x<0)
 simp only [side,p,n]
def atGerm (S:Side)(k:Spin R):Spin R:=match S with | .above=>k | .below=>k⁻¹ | .on=>1
def atVertex (H:V R→R)(K:V R→Spin R)(S:Side)(p:V R):Spin R:=
 if H p=0 then atGerm S (K p) else 1
def weyl {f:R→V R}{m:List (V R)}(H:V R→R)(K:V R→Spin R)(a:Atom f m)(u:Spin R):Spin R:=
 (atVertex H K (side a H) (f a.lo))*u*(atVertex H K (side a H) (f a.hi))⁻¹
theorem weyl_oriented (A:(V R→Prop)→Spin R){f g:R→V R}{m:List (V R)}(a:Atom f m)(b:Atom g m)
 (same:sameCarrier a b)(inj:embedding f)(H:V R→R)(K:V R→Spin R):
 (f a.lo=g b.lo ∧ f a.hi=g b.hi ∧ weyl H K b (directedValue A b)=weyl H K a (directedValue A a)) ∨
 (f a.lo=g b.hi ∧ f a.hi=g b.lo ∧ weyl H K b (directedValue A b)=(weyl H K a (directedValue A a))⁻¹):=by
 have S:=same_side a b H same
 rcases oriented_read A a b same inj with ⟨l,u,e⟩|⟨l,u,e⟩
 · exact .inl ⟨l,u,by simp only [weyl,←l,←u,←S,e]⟩
 · exact .inr ⟨l,u,by simp only [weyl,←l,←u,←S,e,inv_mul,inv_inv,assoc]⟩
def insertion (H:V R→R)(K:V R→Spin R)(p:V R)(L U:Side):Spin R:= (atVertex H K L p)⁻¹*atVertex H K U p
theorem exact_splice {f g:R→V R}{m:List (V R)}(a:Atom f m)(b:Atom g m)
 (joint:f a.hi=g b.lo)(H:V R→R)(K:V R→Spin R)(x y:Spin R):
 weyl H K a x * weyl H K b y =
 atVertex H K (side a H) (f a.lo)*(x*insertion H K (f a.hi) (side a H) (side b H)*y)*(atVertex H K (side b H) (g b.hi))⁻¹:=by
 simp only [weyl,insertion,←joint,assoc]
theorem no_puncture (H:V R→R)(K:V R→Spin R)(p:V R)(off:H p≠0)(L U:Side):insertion H K p L U=1:=by
 simp only [insertion,atVertex,if_neg off,inverseL]
theorem tangency (H:V R→R)(K:V R→Spin R)(p:V R)(S:Side):insertion H K p S S=1:=inverseL _
theorem genuine_crossing (H:V R→R)(K:V R→Spin R)(p:V R)(hit:H p=0):
 insertion H K p .below .above=K p*K p ∧ insertion H K p .above .below=(K p*K p)⁻¹ ∧
 insertion H K p .on .above=K p ∧ insertion H K p .above .on=(K p)⁻¹:=by
 simp only [insertion,atVertex,if_pos hit,atGerm,inv_inv,inv_mul,inv_unit,unitL,unitR,and_self]
#print axioms weyl_oriented
#print axioms exact_splice
#print axioms genuine_crossing
end LQG.Kinematics.AnalyticMesh

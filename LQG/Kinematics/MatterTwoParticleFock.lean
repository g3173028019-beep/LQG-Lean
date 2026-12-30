import LQG.Kinematics.MatterFermionSpatialSwap

/-! Full fixed-number N=2 Fock fiber of two distinct spin-doublet
sites: both on the left, one at each, or both on the right. Restriction
to a basis is obtained from *every* alternating two-mode amplitude. The
space before Gauss reduction has six spin/occupation coefficients;
after reduction it has three independent complex coefficients, not
just the separated singlet. -/
namespace LQG.Kinematics.Matter.Fock
open TwoPetal ClosedCarrier ClosedCarrier.Laws
universe u
variable {K:Type u} [Lean.Grind.CommRing K] (s:Scalars K)
structure Sector (K:Type u) where
  left:K
  mixed:M K
  right:K
namespace Sector
theorem ext {X Y:Sector K} (l:X.left=Y.left) (m:X.mixed=Y.mixed) (r:X.right=Y.right):X=Y:=by
  cases X;cases Y;grind
end Sector
def array (P:Sector K) (x y:Mode):K:=
  match x.1,y.1 with
  | false,false=>P.left*entry eps x.2 y.2
  | true,true=>P.right*entry eps x.2 y.2
  | false,true=>entry P.mixed x.2 y.2
  | true,false=> -entry P.mixed y.2 x.2
def Alternating (f:Mode→Mode→K):Prop:=∀x y,f y x= -f x y
def restrict (f:Mode→Mode→K):Sector K:=
  ⟨f (false,false) (false,true),sample f,f (true,false) (true,true)⟩
theorem array_alt (P:Sector K):Alternating (array P):=by
  rintro ⟨a,b⟩ ⟨c,d⟩;cases a <;> cases b <;> cases c <;> cases d <;> dsimp [array,eps,entry] <;> grind
theorem independent (P:Sector K):restrict (array P)=P:=by
  apply Sector.ext
  · dsimp [restrict,array,eps,entry];grind
  · rfl
  · dsimp [restrict,array,eps,entry];grind
include s in
theorem reconstruct {f:Mode→Mode→K} (h:Alternating f):array (restrict f)=f:=by
  have zero (x:Mode):f x x=0:=s.twice _ (by have e:=h x x;grind)
  funext a b;have t:=h a b;have z:=zero a;rcases a with ⟨i,j⟩;rcases b with ⟨k,l⟩
  cases i <;> cases j <;> cases k <;> cases l <;>
    dsimp [array,restrict,eps,entry,sample] <;> grind
def site (g h:U s) (P:Sector K):Sector K:=⟨P.left,act s g h P.mixed,P.right⟩
def vertexMatrix (g h:U s) (a:Bool):M K:=if a then h.val else g.val
def fiberMove (g h:U s) (f:Mode→Mode→K) (x y:Mode):K:=
  let A:=vertexMatrix s g h x.1;let B:=vertexMatrix s g h y.1
  entry A x.2 false*(f (x.1,false) (y.1,false)*entry B y.2 false+f (x.1,false) (y.1,true)*entry B y.2 true)+
  entry A x.2 true*(f (x.1,true) (y.1,false)*entry B y.2 false+f (x.1,true) (y.1,true)*entry B y.2 true)
theorem from_spin_action (g h:U s) (P:Sector K):fiberMove s g h (array P)=array (site s g h P):=by
  have l:=g.property.1;have r:=h.property.1;dsimp [M.det] at l r
  funext a b;rcases a with ⟨x,i⟩;rcases b with ⟨y,j⟩
  cases x <;> cases y <;> cases i <;> cases j <;> dsimp [fiberMove,vertexMatrix,array,site,act,M.prod,eps,trans,entry] <;> grind
structure Coeff (K:Type u) where
  left:K
  separated:K
  right:K
namespace Coeff
theorem ext {X Y:Coeff K} (l:X.left=Y.left) (m:X.separated=Y.separated) (r:X.right=Y.right):X=Y:=by
  cases X;cases Y;grind
end Coeff
def field (c:Coeff K) (g:U s):Sector K:=⟨c.left,packet s c.separated g,c.right⟩
def readField (F:U s→Sector K):Coeff K:=⟨(F 1).left,(F 1).mixed.b,(F 1).right⟩
def Physical (F:U s→Sector K):Prop:=∀g h a,F (g*a*h⁻¹)=site s g h (F a)
theorem is_physical (c:Coeff K):Physical s (field s c):=by
  intro g h a;apply Sector.ext
  · rfl
  · exact physical_packet s _ _ _ _
  · rfl
theorem field_injective (c:Coeff K):readField s (field s c)=c:=by
  apply Coeff.ext
  · rfl
  · exact read_back s c.separated
  · rfl
theorem gauss_two_particle {F:U s→Sector K} (h:Physical s F):field s (readField s F)=F:=by
  have mids:Gauss s (fun a=>(F a).mixed):=fun g k a=>congrArg Sector.mixed (h g k a)
  have m:=classify s mids;funext a
  have cg:=h a 1 1
  rw [unitR,inv_unit,unitR] at cg
  exact Sector.ext (congrArg Sector.left cg).symm (congrFun m a).symm (congrArg Sector.right cg).symm
theorem complete (F:U s→Sector K):Physical s F ↔ ∃c:Coeff K,F=field s c:=by
  constructor
  · intro h;exact ⟨_,(gauss_two_particle s h).symm⟩
  · rintro ⟨c,rfl⟩;exact is_physical s c
def inner (X Y:Sector K):K:=s.bar X.left*Y.left+hs s X.mixed Y.mixed+s.bar X.right*Y.right
theorem metric (c d:Coeff K) (a:U s):inner s (field s c a) (field s d a)=
    s.bar c.left*d.left+2*s.bar c.separated*d.separated+s.bar c.right*d.right:=by
  change _+hs s (packet s c.separated a) (packet s d.separated a)+_=_
  rw [epsilon_inner];dsimp [field];grind
#print axioms reconstruct
#print axioms from_spin_action
#print axioms complete
#print axioms metric
end LQG.Kinematics.Matter.Fock

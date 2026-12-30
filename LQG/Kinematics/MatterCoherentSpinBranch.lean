import LQG.Kinematics.MatterTransportEdgeErasure
import LQG.Kinematics.MatterDoubletFrames
/-! Actual coherent spin-n/2 edge and normalized arriving matter doublet.
The high and low channel amplitudes are evaluated on the normalized coherent
bra rather than assigned from a dimension count. For n=1 the lower
component is exactly the holonomy-independent edge-erasure channel. -/
namespace LQG.Kinematics.Matter.Binary
open Lean.Grind TwoPetal
variable {K:Type} [CommRing K]
abbrev Spinor (K:Type):=K×K
def power (p:Poly K):Nat→Poly K | 0=>.c 1 | n+1=>.mul p (power p n)
def direction (u:Spinor K):Poly K:=lin u.1 u.2
def coherent (u v:Spinor K) (n:Nat):Pair K:=
 (scale v.1 (power (direction u) n),scale v.2 (power (direction u) n))
def braval (a b:Spinor K) (v:Pair K):K:=
 b.1*eval a.1 a.2 v.1+b.2*eval a.1 a.2 v.2
def dot (a b:Spinor K):K:=a.1*b.1+a.2*b.2
def detv (a b:Spinor K):K:=a.1*b.2-a.2*b.1
theorem at_unit (p:Poly K) (n:Nat) (x y:K) (h:eval x y p=1):
 eval x y (power p n)=1:=by
 induction n with
 | zero=>rfl
 | succ n ih=>dsimp [power,eval];rw [h,ih];grind
theorem pow_grad (d:Bool) (p:Poly K) (n:Nat) (x y:K) (h:eval x y p=1):
 D d x y (power p n)=countK K n*D d x y p:=by
 induction n with
 | zero=>dsimp [power,D,deriv,eval,countK];grind
 | succ n ih=>
   change D d x y p*eval x y (power p n)+eval x y p*D d x y (power p n)=_ 
   rw [h,at_unit p n x y h,ih];dsimp [countK];grind
theorem channel_weights (a b u v:Spinor K) (n:Nat) (hu:dot a u=1) (hv:dot b v=1):
 braval a b (highIn (raised (coherent u v n)))=1+countK K n*dot a v*dot b u ∧
 braval a b (lowIn (lowered (coherent u v n)))=countK K n*detv a b*detv u v:=by
 have ue:eval a.1 a.2 (direction u)=1:=by dsimp [direction,lin,scale,eval,dot] at hu ⊢;grind
 have val:=at_unit (direction u) n a.1 a.2 ue
 have dx:=pow_grad false (direction u) n a.1 a.2 ue
 have dy:=pow_grad true (direction u) n a.1 a.2 ue
 dsimp [D,direction,lin,scale,deriv,eval] at dx dy
 constructor <;> dsimp [braval,coherent,highIn,lowIn,raised,lowered,direction,lin,scale,deriv,eval,dot,detv] at *
 all_goals grind
def conj (s:Scalars K) (u:Spinor K):Spinor K:=(s.bar u.1,s.bar u.2)
def weightSq (s:Scalars K) (r:K):K:=s.bar r*r
theorem born_lower (s:Scalars K) (u v:Spinor K) (n:Nat)
 (hu:dot (conj s u) u=1) (hv:dot (conj s v) v=1):
 braval (conj s u) (conj s v) (lowIn (lowered (coherent u v n)))=
   countK K n*weightSq s (detv u v):=by
 rw [(channel_weights (conj s u) (conj s v) u v n hu hv).2]
 have sub (l r:K):s.bar (l-r)=s.bar l-s.bar r:=by rw [show l-r=l+(-r) from by grind,s.add,s.neg];grind
 dsimp [conj,detv,weightSq];rw [sub,s.mul,s.mul];grind
theorem aligned_no_lower (s:Scalars K) (u:Spinor K) (n:Nat) (h:dot (conj s u) u=1):
 braval (conj s u) (conj s u) (lowIn (lowered (coherent u u n)))=0:=by
 rw [born_lower s u u n h h];have z:detv u u=0:=by dsimp [detv];grind
 rw [z];dsimp [weightSq];grind
#print axioms channel_weights
#print axioms born_lower
end LQG.Kinematics.Matter.Binary

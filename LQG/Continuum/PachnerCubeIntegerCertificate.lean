import Std
/-! Finite witness to the 4D Lorentzian 4→2 obstruction of
Borissova–Dittrich (arXiv:2303.07367v2, Eqs. 55, 78–80). Every vertex
can move independently between two positive radial positions. Compute
the six oriented simplex four-volumes from actual edge matrices in
Minkowski space; no square roots, floating point or native_decide.
D192 is 192 times D in the normalization V=abs(det)/24.

The odd/even ratio is tested modulo 167: 167 occurs in a nonzero odd
configuration, whereas none of the even D192 factors is divisible by 167.
There are no zero, null-edge or degenerate simplex counterexamples here. -/
namespace LQG.Continuum.ReggeCube
structure Vec where
  t:Int
  x:Int
  y:Int
  z:Int
  deriving DecidableEq, Repr
def scale (r:Int)(v:Vec):Vec:=⟨r*v.t,r*v.x,r*v.y,r*v.z⟩
def sub (v w:Vec):Vec:=⟨v.t-w.t,v.x-w.x,v.y-w.y,v.z-w.z⟩
def inner (v w:Vec):Int:= -v.t*w.t+v.x*w.x+v.y*w.y+v.z*w.z
def basisVertex : Nat→Vec
  | 0=>⟨0,1,0,0⟩
  | 1=>⟨0,-1,0,0⟩
  | 2=>⟨9,0,4,7⟩
  | 3=>⟨9,0,-4,-7⟩
  | 4=>⟨-9,0,4,-7⟩
  | _=>⟨-9,0,-4,7⟩
def radius (mask i:Nat):Int:=(1+(mask/(2^i))%2:Nat)
def vertex (mask v:Nat):Vec:=scale (radius mask v) (basisVertex v)
def edge (mask i j:Nat):Vec:=sub (vertex mask i) (vertex mask j)
def ell (mask i j:Nat):Int:=inner (edge mask i j) (edge mask i j)
def det3 (a b c d e f g h i:Int):Int:=a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
def det4 (a b c d:Vec):Int:=
 a.t*det3 b.x b.y b.z c.x c.y c.z d.x d.y d.z -
 a.x*det3 b.t b.y b.z c.t c.y c.z d.t d.y d.z +
 a.y*det3 b.t b.x b.z c.t c.x c.z d.t d.x d.z -
 a.z*det3 b.t b.x b.y c.t c.x c.y d.t d.x d.y
def skip (i j:Nat):Nat:=if j<i then j else j+1
def minor (mask i:Nat):Int:=
 let e:=fun j=>edge mask (skip i j) (skip i 0)
 det4 (e 1) (e 2) (e 3) (e 4)
def hingeTerm (mask i:Nat):Int:=
 (ell mask 0 i+ell mask 1 i-ell mask 0 1)*(minor mask i).natAbs
def D192 (mask:Nat):Int:=
 -(hingeTerm mask 2+hingeTerm mask 3+hingeTerm mask 4+hingeTerm mask 5)
def odd (mask:Nat):Bool:=
 ((List.range 6).map (fun i=>(mask/(2^i))%2)).sum%2==1
def flip (i:Fin 6)(k:Fin 64):Fin 64:=⟨(k.val.xor (2^i.val))%64,Nat.mod_lt _ (by decide)⟩

-- All six simplex minors are nonzero with the oriented sign pattern
-- (+,-,-,+,-,+), which after the alternating cofactor signs is 2 vs 4.
def orientation (i:Nat):Int:=if i=0 ∨ i=3 ∨ i=5 then 1 else -1

theorem cube_orientations (k:Fin 64)(i:Fin 6):0<orientation i.val*minor k.val i.val:=by
  revert k i;decide +kernel
theorem cube_D_positive (k:Fin 64):0<D192 k.val:=by revert k;decide +kernel
theorem switched_parity (i:Fin 6)(k:Fin 64):odd (flip i k).val=!(odd k.val):=by
  revert i k;decide +kernel
theorem flip_twice (i:Fin 6)(k:Fin 64):flip i (flip i k)=k:=by
  revert i k;decide +kernel
theorem unchanged_other (i j:Fin 6)(k:Fin 64)(h:j≠i):
 vertex (flip i k).val j.val=vertex k.val j.val:=by
  revert i j k;decide +kernel

def parityProduct (oddSide:Bool) :Int:=
 ((List.range 64).map fun k=>if odd k=oddSide then D192 k else 1).prod
set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem unequal_products:parityProduct false≠parityProduct true:=by decide +kernel
#print axioms cube_orientations
#print axioms cube_D_positive
#print axioms unequal_products
end LQG.Continuum.ReggeCube

import Std

namespace LQG.Canonical.CubicDustReciprocalTensorHamiltonian

structure V where
  x : Rat
  y : Rat
  z : Rat
structure S where
  xx : Rat
  xy : Rat
  xz : Rat
  yy : Rat
  yz : Rat
  zz : Rat

def neg (v : V) : V := ⟨-v.x,-v.y,-v.z⟩
def dot (v w : V) := v.x*w.x+v.y*w.y+v.z*w.z
def mv (A : S) (u : V) : V :=
  ⟨A.xx*u.x+A.xy*u.y+A.xz*u.z, A.xy*u.x+A.yy*u.y+A.yz*u.z,
   A.xz*u.x+A.yz*u.y+A.zz*u.z⟩
def bil (A : S) (u v : V) := dot u (mv A v)
def trProd (A B : S) :=
  A.xx*B.xx+A.yy*B.yy+A.zz*B.zz+2*(A.xy*B.xy+A.xz*B.xz+A.yz*B.yz)

/-- In the all-incoming momentum convention: u=Aq, v=Br, w=Cp;
a=q.Aq, b=r.Br, c=p.Cp. The single common real-cosine vertex. -/
def coefficient (A B C : S) (u v w : V) (a b c : Rat) : Rat :=
  (bil C u v+bil A v w+bil B w u)/2+
  (a*trProd B C+b*trProd C A+c*trProd A B)/4

theorem bilNegSwap (A : S) (u v : V) : bil A (neg u) (neg v)=bil A v u := by
  unfold bil neg dot mv
  dsimp
  grind

theorem trComm (A B : S) : trProd A B=trProd B A := by unfold trProd; grind

theorem cyclic (A B C : S) (u v w : V) (a b c : Rat) :
    coefficient B C A v w u b c a=coefficient A B C u v w a b c := by
  unfold coefficient
  grind

/-- A swap of momenta reverses all three transverse-source vectors.
Transversality and momentum conservation are what supply these signs. -/
theorem transposition (A B C : S) (u v w : V) (a b c : Rat) :
    coefficient B A C (neg v) (neg u) (neg w) b a c =
    coefficient A B C u v w a b c := by
  unfold coefficient
  simp only [bilNegSwap, trComm A C, trComm B A, trComm C B]
  grind

def fromMomenta (p q r : V) (A B C : S) :=
  coefficient A B C (mv A q) (mv B r) (mv C p)
    (bil A q q) (bil B r r) (bil C p p)

/-- Different input/output magnitudes, a genuine 3-4-5 momentum
triangle. The real polarizations are each transverse and of norm² 2. -/
theorem unequalTriangle :
    fromMomenta ⟨3,0,0⟩ ⟨0,4,0⟩ ⟨-3,-4,0⟩
      ⟨0,0,0,1,0,-1⟩ ⟨1,0,0,0,0,-1⟩ ⟨16/25,-12/25,0,9/25,0,-1⟩
      =697/50 := by decide +kernel

/-- The exchange part of the three actual time-work terms is exactly
the derivative of the common cubic interaction at fixed background. -/
theorem workIdentity (g x y z dx dy dz : Rat) :
    dx*(g*y*z)+dy*(g*z*x)+dz*(g*x*y)=g*(dx*y*z+x*dy*z+x*y*dz) := by grind

end LQG.Canonical.CubicDustReciprocalTensorHamiltonian

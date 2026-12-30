import LQG.Geometry.UnequalPhysicalContraction
/-! Adjacent hopping of the two actual magnetic pair-grasps on the
complete general four-face shape chart. Occupancy zero endpoints included.
The two routes are obtained by differentiation before restricting to
a shape chart, so their coefficients are not fitted to a Racah table. -/
namespace LQG.Geometry.UnequalBidiagonalGrasps
open Std Lean.Grind LQG.Geometry.UnequalPhysicalContraction LQG.Geometry.SchwingerShapeReduction
open LQG.Geometry.EqualSpinShapeTransfer (first)
variable {R:Type} [CommRing R]
attribute [local instance] Semiring.natCast
def basis (r s t u v w:Nat) (z:Boundary R):R:=
 (detCD z)^w*(detAB z)^r*(val s t z .a)*(val u v z .b)
def diag (r s t u v:Nat):R:=(r:R)*((r:R)+(s:R)+(t:R)+(u:R)+(v:R)+1)
theorem vanishing (s t u v:Nat) (ok:t=0 ∨ u=0) (z:Boundary R):
 gradD s t z .a*gradC u v z .b=0:=by
 rcases ok with rfl|rfl <;> simp only [gradD,gradC,first] <;> grind
theorem nohop (r s t u v w:Nat) (ok:t=0∨u=0) (fin:s=0∨v=0) (z:Boundary R):
 physical r s t u v w z=diag r s t u v*basis r s t u v w z:=by
 rw [monomial,vanishing _ _ _ _ ok]
 rcases fin with rfl|rfl <;> simp only [gradC,gradD,first,diag,basis] <;> grind

theorem neighboring (r s t u v w:Nat) (ok:t=0∨u=0) (z:Boundary R):
 physical r (s+1) t u (v+1) w z=
 diag r (s+1) t u (v+1)*basis r (s+1) t u (v+1) w z+
 ((s:R)+1)*((v:R)+1)*basis (r+1) s t u v (w+1) z := by
 rw [monomial,vanishing _ _ _ _ ok]
 simp only [diag,basis,val,gradC,gradD,first,Semiring.pow_succ]
 grind

def perm : Leg→Leg | .a=>.a | .b=>.c | .c=>.b | .d=>.d
def swapBC (z:Boundary R):Boundary R:=fun i=>z (perm i)
theorem minusPow (a:R) (n:Nat):(-a)^n=(-1:R)^n*a^n:=by
 induction n with
 | zero=>simp [Semiring.pow_zero];grind
 | succ n ih=>rw [Semiring.pow_succ (-a),ih,Semiring.pow_succ (-1:R),Semiring.pow_succ a];grind
theorem signunit (n:Nat):(-1:R)^n*(-1:R)^n=1:=by
 induction n with
 | zero=>simp [Semiring.pow_zero];grind
 | succ n ih=>rw [Semiring.pow_succ];grind
theorem swapped (r s t u v w:Nat) (z:Boundary R):
 basis s r t u w v (swapBC z)=(-1:R)^u*basis r s t u v w z := by
 have bc:bracket (swapBC z) .b .c= -bracket z .b .c:=by unfold swapBC perm bracket;grind
 unfold basis detAB detCD val;rw [bc,minusPow]
 simp only [swapBC,perm,bracket];grind
/-- Same physical contraction on a,c, after transposing b and c and
removing the orientation sign of its unchanged [bc]^u factor. -/
def physicalAC (r s t u v w:Nat) (z:Boundary R):R:=
 (-1:R)^u*physical s r t u w v (swapBC z)
theorem other_step (r s t u v w:Nat) (ok:t=0∨u=0) (z:Boundary R):
 physicalAC (r+1) s t u v (w+1) z=
 diag s (r+1) t u (w+1)*basis (r+1) s t u v (w+1) z+
 ((r:R)+1)*((w:R)+1)*basis r (s+1) t u (v+1) w z := by
 rw [physicalAC,neighboring _ _ _ _ _ _ ok,swapped,swapped]
 have h:=signunit (R:=R) u;grind
theorem other_stop (r s t u v w:Nat) (ok:t=0∨u=0) (fin:r=0∨w=0) (z:Boundary R):
 physicalAC r s t u v w z=diag s r t u w*basis r s t u v w z := by
 rw [physicalAC,nohop _ _ _ _ _ _ ok fin,swapped]
 have h:=signunit (R:=R) u;grind
#print axioms neighboring
#print axioms other_step
end LQG.Geometry.UnequalBidiagonalGrasps

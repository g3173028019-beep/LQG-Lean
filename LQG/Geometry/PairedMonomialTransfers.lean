import LQG.Geometry.PairedSpinorLift
import LQG.Geometry.FourFaceFiniteTransform
/-! Exact Cartan/triangular transfer at face occupancies m+p,m+p,m,m.
The second mixed grasp has raising coefficient (m−k)(m+p−k), not its
equal-spin square; the diagonal 01 shift is independent of the channel. -/
namespace LQG.Geometry.PairedMonomialTransfers
open Lean.Grind LQG.Geometry.SchwingerShapeReduction LQG.Geometry.EqualSpinShapeTransfer
open LQG.Geometry.FourSpinorJets LQG.Geometry.PairedSpinorLift
open LQG.Geometry.FourFaceFiniteTransform
set_option maxHeartbeats 1950000
variable {R:Type} [CommRing R]
attribute [local instance] Semiring.natCast

def liftUp (p a b:Nat) (u v:R) := ((p:R)+(a:R))*first a u*v^(b+1)
theorem rising (p a b:Nat) (u v:R) :
 liftUp p (a+1) b u v=((p:R)+a+1)*((a:R)+1)*u^a*v^(b+1) := by
 simp only [liftUp,first,Semiring.natCast_succ];grind

theorem physical (z:Boundary R) (p a b:Nat) :
 let u:=U z;let v:=V z;let f:=u^a*v^b;let h:=B0 z
 lifted z .ab p (mon a b)=h^p*(((a:R)*((a:R)+2*(b:R)+1)+(p:R)*(p+1+2*((a:R)+b)))*f+lo a b u v) ∧
 lifted z .ac p (mon a b)=h^p*((b:R)*(2*(a:R)+(b:R)+p+1)*f+liftUp p a b u v) := by
 obtain ⟨l,r⟩:=radial_lift z p (mon a b);have src:=physical_transfer z a b
 simp only [src.1,src.2.1,exponents] at l r
 let u:=U z;let v:=V z;let h:=B0 z
 have eu:=euler1 (R:=R) a u;have ev:=euler1 (R:=R) b v
 constructor
 · rw [l]
   calc _ = h^p*((a:R)*(a+2*(b:R)+1)*(u^a*v^b)+lo a b u v+
      (p:R)*(p+1)*(u^a*v^b)+2*(p:R)*((u*first a u)*v^b+u^a*(v*first b v))) := by dsimp [u,v,h];grind
        _ = _ := by rw [eu,ev];dsimp [h,u,v];grind
 · rw [r]
   calc _ = h^p*((b:R)*(2*(a:R)+b+1)*(u^a*v^b)+hi a b u v+
      (p:R)*(first a u*v^(b+1)+u^a*(v*first b v))) := by dsimp [u,v,h];simp only [Semiring.pow_succ];grind
        _ = _ := by rw [ev];dsimp [h,u,v,liftUp,hi];grind

theorem x_monomial (m p k:Nat) (hk:k≤m) (z:Boundary Rat) :
 lifted z .ab p (mon (m-k) k)=(B0 z)^p*(xDiag (m+p) k*F m k z+lx m k z) := by
 have t:=congrArg (fun i:Nat=>(i:Rat)) (show m-k+k=m by omega)
 simp only [Semiring.natCast_add] at t
 rw [(physical z p (m-k) k).1];simp only [xDiag,F,lx,Semiring.natCast_add];grind

def ydiag (m p k:Nat) : Rat := (k:Rat)*(2*(m:Rat)+p-k+1)
theorem y_monomial (m p k:Nat) (hk:k≤m) (z:Boundary Rat) :
 lifted z .ac p (mon (m-k) k)=(B0 z)^p*(ydiag m p k*F m k z+liftUp p (m-k) k (U z) (V z)) := by
 have t:=congrArg (fun i:Nat=>(i:Rat)) (show m-k+k=m by omega)
 simp only [Semiring.natCast_add] at t
 rw [(physical z p (m-k) k).2];unfold ydiag F;grind

theorem upper_step (m p k:Nat) (z:Boundary Rat) (hk:k<m) :
 liftUp p (m-k) k (U z) (V z)=((m:Rat)-k)*((m:Rat)+p-k)*F m (k+1) z := by
 have s:m-k=(m-(k+1))+1:=by omega
 have u:=congrArg (fun t:Nat=>(t:Rat)) (show m-(k+1)+1+k=m by omega)
 simp only [Semiring.natCast_add] at u;rw [s,rising];unfold F;grind
#print axioms x_monomial
#print axioms y_monomial
end LQG.Geometry.PairedMonomialTransfers

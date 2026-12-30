import LQG.Geometry.UnequalMagneticVolumeGap
/-! Transfer arbitrary finite packets (not only individual chart
coordinates) through the physical pair-grasp magnetic sums. Enables
composition of actual chart operators on states. -/
namespace LQG.Geometry.UnequalMagneticPackets
open Lean.Grind Std
open LQG.Geometry.SchwingerShapeReduction LQG.Geometry.UnequalShapeEnvelope
open LQG.Geometry.FourFaceMatchingSpace LQG.Geometry.UnequalCutIdentification
open LQG.Geometry.UnequalMeasuredChart
open LQG.Geometry.UnequalJacobiCrossing (Y R)
open LQG.Geometry.UnequalJacobiWaves (den)
open LQG.Geometry.UnequalVolumeColumns (K)
open LQG.Geometry.FourFaceFiniteTransform (sums sum_congr sum_shift sum_add)
open LQG.Geometry.UnequalBidiagonalGrasps (basis)
open LQG.Geometry.UnequalPhysicalContraction (detCD detAB val)
set_option maxRecDepth 8192
def G (m:Spins) (n i:Nat) (z:Boundary Rat):=phi m (n-i) i z
def packet (m:Spins) (n:Nat) (f:Nat→Rat) (z:Boundary Rat):=sums (n+1) (fun k=>f k*G m n k z)
/-- The raw finite constituent magnetic ket's mixed-jet derivative,
by linearity over the finite packet. P01,02 differentiate each factor. -/
def measured (m:Spins) (n:Nat) (p:Bool) (f:Nat→Rat) (z:Boundary Rat):=
 sums (n+1) (fun k=>f k*(if p then P01 m (n-k) k z else P02 m (n-k) k z))
def leftTerm (m:Spins) (n:Nat) (z:Boundary Rat):Nat→Rat
 | 0=>0 | k+1=>den (C m) k*G m n k z
def rightTerm (m:Spins) (n:Nat) (z:Boundary Rat) (k:Nat):=R n (A m) (k:Rat)*G m n (k+1) z
def rightIn (m:Spins) (n:Nat) (f:Nat→Rat):Nat→Rat
 | 0=>0 | k+1=>R n (A m) (k:Rat)*f k

theorem raw_span (m:Spins) (h k:Nat) (z:Boundary Rat):
 phi m h k z=env m z*(U z^h*V z^k):=by
 simp only [phi,basis,val,detAB,detCD,env,braw,edgeEnds,U,V,CommSemiring.mul_pow,Semiring.pow_add]
 grind
theorem shifted (n:Nat) (a b:Nat→Rat) (s:a 0=0) (d:b n=0) (r:∀k,k<n→a (k+1)=b k):
 sums (n+1) a=sums (n+1) b:=by
 have x:=sum_shift n a;have y:=sum_congr n (fun i=>a (i+1)) b r
 rw [y,s] at x;simp only [sums,d];grind
theorem first (m:Spins) (n k:Nat) (h:k≤n) (z:Boundary Rat):
 P01 m (n-k) k z=ld m n k*G m n k z+leftTerm m n z k:=by
 cases k with
 | zero=>simp only [G,leftTerm,Nat.sub_zero];rw [(ends m n z).1];grind
 | succ k=>
   have z1:=abstep m (n-(k+1)) k z
   rw [show n-(k+1)+(k+1)=n by omega,show n-(k+1)+1=n-k by omega] at z1
   rw [z1];simp only [G,leftTerm,den]
   rw [show (k:Rat)+1+(C m:Rat)=(k:Rat)+(C m:Rat)+1 by grind]
theorem second (m:Spins) (n k:Nat) (h:k≤n) (z:Boundary Rat):
 P02 m (n-k) k z=md m n k*G m n k z+rightTerm m n z k:=by
 by_cases eq:k=n
 · subst k
   simp only [G,rightTerm,Nat.sub_self];rw [(ends m n z).2];unfold R;grind
 · have z1:=acstep m (n-(k+1)) k z
   rw [show n-(k+1)+1=n-k by omega,show n-k+k=n by omega] at z1
   have ar:=congrArg (fun x:Nat=>(x:Rat)) (show n-(k+1)+1+k=n by omega)
   simp only [Semiring.natCast_add,Semiring.natCast_one] at ar
   have H:((n-(k+1):Nat):Rat)+1=(n:Rat)-k:=by grind
   rw [H] at z1;rw [z1];simp only [G,rightTerm,R]
   rw [show (n:Rat)-(k:Rat)+(A m:Rat)=(n:Rat)+(A m:Rat)-(k:Rat) by grind]

theorem action01 (m:Spins) (n:Nat) (f:Nat→Rat) (ed:f (n+1)=0) (z:Boundary Rat):
 measured m n true f z=packet m n (fun k=>lambda m n*f k+K (C m) ((C m:Rat)+(E m:Rat)) f k) z:=by
 let t:=fun k=>f k*leftTerm m n z k
 let w:=fun k=>den (C m) k*f (k+1)*G m n k z
 have sh:sums (n+1) t=sums (n+1) w:=by
   apply shifted n t w
   · dsimp only [t,leftTerm];grind
   · simp only [w,ed];grind
   · intro k _;simp only [t,w,leftTerm];grind
 let b:=fun k=>f k*(ld m n k*G m n k z)
 have one:measured m n true f z=sums (n+1) (fun k=>b k+t k):=by
   unfold measured;apply sum_congr;intro k hk
   simp only [ite_true];rw [first m n k (by omega)];dsimp only [b,t];grind
 rw [one,sum_add,sh,←sum_add];unfold packet;apply sum_congr;intro k _
 dsimp only [b,w,ld,K];grind

theorem action02 (m:Spins) (n:Nat) (f:Nat→Rat) (z:Boundary Rat):
 measured m n false f z=packet m n (fun k=>eta m n*f k+Y n (A m) (E m) f k) z:=by
 let t:=fun k=>f k*rightTerm m n z k
 let w:=fun k=>rightIn m n f k*G m n k z
 have sh:sums (n+1) w=sums (n+1) t:=by
   apply shifted n w t
   · dsimp only [w,rightIn];grind
   · dsimp only [t,rightTerm,R];grind
   · intro k _;dsimp only [t,w,rightIn,rightTerm];grind
 let b:=fun k=>f k*(md m n k*G m n k z)
 have one:measured m n false f z=sums (n+1) (fun k=>b k+t k):=by
   unfold measured;apply sum_congr;intro k hk
   simp only [Bool.false_eq_true,ite_false];rw [second m n k (by omega)];dsimp only [b,t];grind
 rw [one,sum_add,←sh,←sum_add];unfold packet;apply sum_congr;intro k _
 cases k <;> simp only [b,w,md,rightIn,Y,Semiring.natCast_succ,Semiring.natCast_zero] <;> grind
#print axioms raw_span
#print axioms action01
#print axioms action02
end LQG.Geometry.UnequalMagneticPackets

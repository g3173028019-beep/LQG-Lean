import LQG.Geometry.LegendreSchwingerChart
/-! Lift coefficient identities to actual evaluations of the two mixed
spinor derivatives on finite n-spin polynomial waves. All shifts are
summed with their true lower and upper endpoints, including k=n and n=0. -/
namespace LQG.Geometry.FourFaceFiniteTransform
open Lean.Grind LQG.Geometry.SchwingerShapeReduction LQG.Geometry.FourSpinorJets
open LQG.Geometry.EqualSpinShapeTransfer LQG.Geometry.LegendreSchwingerChart
set_option maxHeartbeats 1900000
def sums : Nat→(Nat→Rat)→Rat | 0,_=>0 | m+1,f=>sums m f+f m
theorem sum_congr (m:Nat) (f g:Nat→Rat) (h:∀k,k<m→f k=g k) : sums m f=sums m g := by
 induction m with
 | zero=>rfl
 | succ m ih=>rw [sums,sums,ih (fun k hk=>h k (by omega)),h m (by omega)]
theorem sum_add (m:Nat) (f g:Nat→Rat) : sums m (fun i=>f i+g i)=sums m f+sums m g := by
 induction m with
 | zero=>simp [sums];grind
 | succ m ih=>simp only [sums,ih];grind
theorem sum_scale (m:Nat) (a:Rat) (f:Nat→Rat) : sums m (fun i=>a*f i)=a*sums m f := by
 induction m with
 | zero=>simp [sums]
 | succ m ih=>simp only [sums,ih];grind
theorem sum_shift (m:Nat) (f:Nat→Rat) : sums m (fun i=>f (i+1))+f 0=sums m f+f m := by
 induction m with
 | zero=>rfl
 | succ m ih=>simp only [sums];grind

def combine (f g:Poly Rat) (a:Rat) : Poly Rat := .add f (.mul (.c a) g)
theorem pair_combine (z:Boundary Rat) (p:Pair) (f g:Poly Rat) (a:Rat) :
 pairAct z p (combine f g a)=pairAct z p f+a*pairAct z p g := by
 simp only [combine,pairAct,jEval,jc,ja,jm];grind

def F (n k:Nat) (z:Boundary Rat) := U z^(n-k)*V z^k
def packet (n:Nat) (f:Nat→Rat) : Nat→Poly Rat
 | 0=>.c 0 | m+1=>combine (packet n f m) (mon (n-m) m) (f m)
def eval (n:Nat) (f:Nat→Rat) (z:Boundary Rat) := sums (n+1) (fun k=>f k*F n k z)

theorem actual_packet (n m:Nat) (f:Nat→Rat) (p:Pair) (z:Boundary Rat) :
  pairAct z p (packet n f m)=sums m (fun k=>f k*pairAct z p (mon (n-k) k)) := by
 induction m with
 | zero=>simp [packet,sums,pairAct,jEval,jc];grind
 | succ m ih=>simp only [packet,pair_combine,sums,ih]

def lx (n k:Nat) (z:Boundary Rat) := lo (n-k) k (U z) (V z)
def uy (n k:Nat) (z:Boundary Rat) := hi (n-k) k (U z) (V z)
def yDiag (n k:Nat) := (k:Rat)*(2*(n:Rat)-k+1)
def xDiag (n k:Nat) := ((n:Rat)-k)*((n:Rat)+k+1)
theorem monomial (n k:Nat) (h:k≤n) (z:Boundary Rat) :
 pairAct z .ab (mon (n-k) k)=xDiag n k*F n k z+lx n k z ∧
 pairAct z .ac (mon (n-k) k)=yDiag n k*F n k z+uy n k z := by
 have a:=physical_transfer z (n-k) k
 have hnat:=congrArg (fun u:Nat=>(u:Rat)) (show n-k+k=n by omega)
 simp only [Semiring.natCast_add] at hnat
 unfold xDiag yDiag F lx uy;constructor
 · rw [a.1];grind
 · rw [a.2.1];grind

theorem lx_step (n k:Nat) (hk:k<n) (z:Boundary Rat) : lx n (k+1) z=d k*F n k z := by
 unfold lx F d;rw [lower_step,show n-(k+1)+1=n-k by omega]
theorem uy_step (n k:Nat) (hk:k<n) (z:Boundary Rat) :
    uy n k z=((n:Rat)-k)^2*F n (k+1) z := by
 have h0:n-k=(n-(k+1))+1:=by omega
 have hn:=congrArg (fun a:Nat=>(a:Rat)) (show (n-(k+1))+1+k=n by omega)
 simp only [Semiring.natCast_add] at hn
 unfold uy F;rw [h0,upper_step];grind
theorem zero_ends (n:Nat) (z:Boundary Rat) : lx n 0 z=0 ∧ uy n n z=0 := by
 simp [lx,uy,lo,hi,first]

/-- The predecessor coordinates for M02 are zero at r=0. -/
def incoming (n:Nat) (f:Nat→Rat) (z:Boundary Rat) : Nat→Rat
 | 0=>0 | k+1=>((n:Rat)-k)^2*f k*F n (k+1) z

theorem x_transfer (n:Nat) (f:Nat→Rat) (z:Boundary Rat) (end0:f (n+1)=0) :
    pairAct z .ab (packet n f (n+1))=eval n (xApply n f) z := by
 rw [actual_packet]
 let tail:=fun k=>f k*lx n k z
 let fine:=fun k=>d k*f (k+1)*F n k z
 have same:sums n (fun k=>tail (k+1))=sums n fine := by
   apply sum_congr;intro k hk;dsimp only [tail,fine];rw [lx_step n k hk];grind
 have tr:sums (n+1) tail=sums (n+1) fine := by
   have sh:=sum_shift n tail;rw [same] at sh
   simp only [sums]
   have lz:tail 0=0:=by dsimp [tail];rw [(zero_ends n z).1];grind
   have hz:fine n=0:=by simp [fine,end0]
   rw [lz] at sh;rw [hz];grind
 have src:sums (n+1) (fun k=>f k*pairAct z .ab (mon (n-k) k))=
     sums (n+1) (fun k=>f k*(xDiag n k*F n k z)+tail k) := by
   apply sum_congr;intro k hk;rw [(monomial n k (by omega) z).1];dsimp [tail];grind
 rw [src,sum_add,tr,←sum_add];unfold eval;apply sum_congr;intro k _
 unfold fine xApply xDiag;grind

theorem y_transfer (n:Nat) (f:Nat→Rat) (z:Boundary Rat) :
    pairAct z .ac (packet n f (n+1))=eval n (yApply n f) z := by
 rw [actual_packet]
 let head:=fun k=>f k*uy n k z
 have same:sums n (fun k=>incoming n f z (k+1))=sums n head := by
   apply sum_congr;intro k hk;dsimp only [head,incoming];rw [uy_step n k hk];grind
 have tr:sums (n+1) head=sums (n+1) (incoming n f z) := by
   have sh:=sum_shift n (incoming n f z);rw [same] at sh;simp only [sums]
   have hz:head n=0:=by dsimp [head];rw [(zero_ends n z).2];grind
   rw [hz];change sums n head+0=sums n _+_ at sh;grind
 have src:sums (n+1) (fun k=>f k*pairAct z .ac (mon (n-k) k))=
     sums (n+1) (fun k=>f k*(yDiag n k*F n k z)+head k) := by
   apply sum_congr;intro k hk;rw [(monomial n k (by omega) z).2];dsimp [head];grind
 rw [src,sum_add,tr,←sum_add];unfold eval;apply sum_congr;intro k _
 cases k <;> simp only [incoming,yApply,yDiag,Semiring.natCast_succ] <;> grind
#print axioms x_transfer
#print axioms y_transfer
end LQG.Geometry.FourFaceFiniteTransform

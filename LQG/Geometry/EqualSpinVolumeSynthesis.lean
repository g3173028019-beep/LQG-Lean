import LQG.Geometry.EqualSpinVolumeParity
import LQG.Geometry.ShapePolynomialUniqueness
/-! Assemble measured commutator columns on arbitrary rational wave
components. A triangular coherent Legendre synthesis is injective
without using a matrix rank oracle. The volume rows thus test an actual
coherent boundary amplitude, not just an abstract Jacobi matrix. -/
namespace LQG.Geometry.EqualSpinVolumeSynthesis
open Lean.Grind LQG.Geometry.LegendreSchwingerChart LQG.Geometry.FourFaceFiniteTransform
open LQG.Geometry.EqualSpinVolumeColumns LQG.Geometry.EqualSpinVolumeParity
open LQG.Geometry.ShapePolynomialUniqueness LQG.Geometry.SchwingerShapeReduction
set_option maxHeartbeats 1700000

def synth (m:Nat) (g:Nat→Rat) (r:Nat) := sums m (fun k=>g k*P k r)
def weights (w:Nat→Rat) (k:Nat) := (2*(k:Rat)+1)*w k

theorem zero_sum (m:Nat) (f:Nat→Rat) (h:∀k,k<m→f k=0) : sums m f=0 := by
 induction m with
 | zero=>rfl
 | succ m ih=>rw [sums,ih (fun k hk=>h k (by omega)),h m (by omega)];grind
theorem outside (m r:Nat) (g:Nat→Rat) (hr:m≤r) : synth m g r=0 := by
 unfold synth;apply zero_sum;intro k hk;rw [off_chart (r:=r) k (by omega)];grind

theorem undo (m:Nat) (g:Nat→Rat) (h:∀r,r<m→synth m g r=0) : ∀k,k<m→g k=0 := by
 induction m with
 | zero=>intro k hk;omega
 | succ m ih=>
   have hr:=h m (by omega)
   change synth m g m+g m*P m m=0 at hr
   rw [outside m m g (by omega)] at hr
   have hz:g m=0:=by apply cancel _ _ _ (leading_nonzero m);grind
   have hi:∀r,r<m→synth m g r=0 := by
     intro r h';have hh:=h r (by omega)
     change synth m g r+g m*P m r=0 at hh
     rw [hz] at hh;grind
   intro k hk;by_cases e:k=m
   · simpa [e] using hz
   · exact ih hi k (by omega)

theorem Kadd (n:Nat) (f g:Nat→Rat) (t:Rat) (r:Nat) :
   K n (fun k=>f k+t*g k) r=K n f r+t*K n g r := by
 have x:(xApply n (fun k=>f k+t*g k))=(fun k=>xApply n f k+t*xApply n g k) := by
   funext i;unfold xApply;grind
 have y (f g:Nat→Rat) (r:Nat) : yApply n (fun k=>f k+t*g k) r=yApply n f r+t*yApply n g r := by
   cases r <;> simp only [yApply] <;> grind
 unfold K;rw [x,y,show yApply n (fun k=>f k+t*g k)=fun i=>yApply n f i+t*yApply n g i from funext (y _ _)]
 unfold xApply;grind

theorem linear_K (n m:Nat) (w:Nat→Rat) (r:Nat) :
 K n (synth m (weights w)) r=sums m (fun k=>w k*(rise n k*P ((k:Rat)+1) r-fall n k*P ((k:Rat)-1) r)) := by
 induction m with
 | zero=>
   change K n (fun _=>0) r=0
   have x:xApply n (fun _=>0)=fun _=>0 := by funext;unfold xApply;grind
   have y:yApply n (fun _=>0)=fun _=>0 := by funext i;cases i <;> simp [yApply] <;> grind
   unfold K;rw [x,y];simp only [x,y];grind
 | succ m ih=>
   have ex:synth (m+1) (weights w)=fun r=>synth m (weights w) r+weights w m*P m r := rfl
   rw [ex,Kadd,ih,sums]
   have h:=oriented_column n (m:Rat) r;unfold weights
   rw [←h];grind

theorem shift_up (n:Nat) (f g:Nat→Rat) (h₁:f n=0) (h₂:g 0=0) (h:∀k,k<n→f k=g (k+1)) :
   sums (n+1) f=sums (n+1) g := by
 have e:=sum_shift n g;rw [←sum_congr n f (fun k=>g (k+1)) h,h₂] at e
 simp only [sums,h₁];grind

def enterU (n:Nat) (w:Nat→Rat) : Nat→Rat
 | 0=>0 | k+1=>rise n k*w k
def enterD (n:Nat) (w:Nat→Rat) (k:Nat) := fall n ((k+1:Nat):Rat)*w (k+1)

theorem assembled (n:Nat) (w:Nat→Rat) (end0:w (n+1)=0) (r:Nat) :
 K n (synth (n+1) (weights w)) r=synth (n+1) (row n w) r := by
 let a:=fun k:Nat=>w k*(rise n k*P ((k:Rat)+1) r)
 let b:=fun k:Nat=>w k*(fall n k*P ((k:Rat)-1) r)
 let inA:=fun k:Nat=>enterU n w k*P k r
 let inB:=fun k:Nat=>enterD n w k*P k r
 have sa:sums (n+1) a=sums (n+1) inA := by
   apply shift_up
   · dsimp [a];rw [(irreducible n n).2.2.1];grind
   · dsimp [inA,enterU];grind
   · intro k _;simp only [a,inA,enterU,Semiring.natCast_succ];grind
 have sb:sums (n+1) b=sums (n+1) inB := by
   symm;apply shift_up
   · dsimp [inB,enterD];rw [end0];grind
   · dsimp [b];rw [(irreducible n 0).2.2.2];grind
   · intro k _;simp only [b,inB,enterD,Semiring.natCast_succ];rw [show (k:Rat)+1-1=k by grind];grind
 rw [linear_K]
 have eq₁:sums (n+1) (fun k=>w k*(rise n k*P ((k:Rat)+1) r-fall n k*P ((k:Rat)-1) r))=
   sums (n+1) (fun k=>a k+(-1)*b k):=sum_congr _ _ _ (fun k _=>by dsimp [a,b];grind)
 rw [eq₁,sum_add,sum_scale,sa,sb,←sum_scale,←sum_add]
 unfold synth;apply sum_congr;intro k _
 cases k <;> simp only [inA,inB,row,enterU,enterD,Semiring.natCast_succ] <;> grind
#print axioms assembled
#print axioms undo
end LQG.Geometry.EqualSpinVolumeSynthesis

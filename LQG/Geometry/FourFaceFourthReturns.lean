import LQG.Geometry.JacobiShapeMetric
/-! Fourth spectral trace from four successive measured volume actions.
On a path a returning length-four walk either reuses a bond or traverses
two adjacent bonds, with multiplicities two and four after node summation.
The proof uses the actions themselves, including the first and last rows. -/
namespace LQG.Geometry.FourFaceFourthReturns
open Lean.Grind LQG.Geometry.EqualSpinVolumeChain LQG.Geometry.FourFaceVolumeTrace
open LQG.Geometry.FourFaceMeanSquareVolume LQG.Geometry.LegendreSchwingerChart
open LQG.Geometry.FourFaceFiniteTransform LQG.Geometry.VolumeRayleighForm
set_option maxHeartbeats 2000000

def u (n k:Nat) := W n (k+1)/wt k
def v (n k:Nat) := W n (k+1)/wt (k+1)
def step (n:Nat) (f:Nat→Rat) : Nat→Rat
 | 0=>u n 0*f 1 | k+1=>v n k*f k+u n (k+1)*f (k+2)
def ell (n:Nat) : Nat→Rat | 0=>0 | k+1=>u n k*v n k
def diag (n k:Nat) := step n (step n (step n (step n (basis k)))) k
def trace (n:Nat) := sums (n+1) (diag n)
theorem true_step (n:Nat) (f:Nat→Rat) (k:Nat) : wt k*step n f k=path n f k := by
 have a (k:Nat):wt k*u n k=W n (k+1):=divide _ _ (wtNz k)
 have b (k:Nat):wt (k+1)*v n k=W n (k+1):=divide _ _ (wtNz _)
 cases k with
 | zero=>simp only [step,path];have h:=a 0;grind
 | succ k=>simp only [step,path];have h:=a (k+1);have g:=b k;grind

theorem measured_link (n k:Nat) : ell n k=link n k := by
 cases k with
 | zero=>rfl
 | succ k=>
   have a:wt k*u n k=W n (k+1):=divide _ _ (wtNz k)
   have b:wt (k+1)*v n k=W n (k+1):=divide _ _ (wtNz _)
   apply cancel _ _ (wt k*wt (k+1)) (productNz _ _ (wtPos k) (wtPos _))
   calc _ = (wt k*u n k)*(wt (k+1)*v n k) := by simp only [ell];grind
        _ = _ := by rw [a,b,linknum];simp only [W,A,Semiring.natCast_succ];grind

theorem local_returns (n k:Nat) : diag n k=
 (ell n k+ell n (k+1))^2+ell n (k+1)*ell n (k+2)+ell n k*ell n (k-1) := by
 cases k with
 | zero=>simp [diag,step,ell,basis] <;> grind
 | succ k=>
   cases k with
   | zero=>simp [diag,step,ell,basis] <;> grind
   | succ k=>simp [diag,step,ell,basis] <;> grind

theorem equal_shift (n:Nat) (f:Nat→Rat) (h:f 0=0) (z:f (n+1)=0) :
 sums (n+1) (fun k=>f (k+1))=sums (n+1) f := by
 have s:=sum_shift (n+1) f;rw [h,z] at s;grind

/-- Two end returns per bond, four per touching bond-pair. No closed
length-four walk using non-adjacent bonds has been counted. -/
theorem trace_returns (n:Nat) : trace n=
 sums n (fun k=>2*(link n (k+1))^2+4*(link n (k+1))*link n k) := by
 let L:=ell n
 let B:=fun k=>L k*L (k+1)
 let R:=fun k=>L k*L (k-1)
 let S:=fun k=>(L k)^2
 have z0:L 0=0:=rfl
 have z:L (n+1)=0:=by change u n n*v n n=0;unfold u;rw [(end_weights n).2,Field.div_eq_mul_inv];grind
 have s:=equal_shift n S (by dsimp [S];rw [z0];decide) (by dsimp [S];rw [z];decide)
 have b:=equal_shift n B (by dsimp [B];rw [z0];grind) (by dsimp [B];rw [z];grind)
 have rr:=equal_shift n R (by dsimp [R];rw [z0];grind) (by dsimp [R];rw [z];grind)
 have br:sums (n+1) B=sums (n+1) R := by
   rw [←rr];apply sum_congr;intro k _;dsimp [B,R];grind
 have ex:trace n=sums (n+1) S+sums (n+1) (fun k=>S (k+1))+2*sums (n+1) B+
   sums (n+1) (fun k=>B (k+1))+sums (n+1) R := by
   rw [←sum_scale,←sum_add,←sum_add,←sum_add,←sum_add];apply sum_congr;intro k _
   rw [local_returns];dsimp [S,B,R,L];grind
 let pay:=fun k=>2*S (k+1)+4*B k
 have aux:trace n=sums (n+1) pay := by
   dsimp only [pay];rw [sum_add,sum_scale,sum_scale];grind
 have last:pay n=0:=by dsimp [pay,S,B];rw [z];grind
 rw [aux,remove_last _ _ last];apply sum_congr;intro k _
 dsimp [pay,S,B,L];rw [measured_link,measured_link];grind
#print axioms local_returns
#print axioms trace_returns
end LQG.Geometry.FourFaceFourthReturns

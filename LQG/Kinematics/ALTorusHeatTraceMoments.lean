import LQG.Kinematics.ALMarkedSphereSpinGap
/-! First Wilson curvature moment of a heat-regularized SU₂ handle commutator.
After exact Schur contraction, the fundamental character times spin n/2
has neighbors (n±1)/2 with reciprocal dimensions. We contract all rows,
including the n=0 endpoint and the two possible central punctures.
The two remaining positive/alternating tails telescope exactly. -/
namespace LQG.Kinematics.TorusHeatRows
open Lean.Grind
open LQG.Kinematics.MarkedSphere (count count_nonneg)
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def ssum (f:Nat→R): Nat→R | 0=>0 | n+1=>ssum f n+f n
def sign (p:R):Nat→R | 0=>1 | n+1=>p*sign p n
def dim (n:Nat):R:=count n+1
def c (n:Nat):R:=(dim n)*(dim n+2)
def tail (n:Nat):R:=2/(c n:R)
def neighbor (n:Nat):R:=(dim n+1)*((1/(dim n:R))+(1/(dim n+2:R)))
theorem dpos (n:Nat):0<(dim n:R):=by have h:=count_nonneg (R:=R) n;dsimp [dim];grind
theorem cpos (n:Nat):0<(c n:R):=by
 have h:=dpos (R:=R) n
 exact OrderedRing.mul_pos h (show 0<(dim n:R)+2 by grind)
theorem neighbor_read (n:Nat):neighbor (R:=R) n=2+tail n:=by
 let d:R:=dim n
 have h:0<d:=dpos n
 have a:d*(1/d)=1:=by grind
 have b:(d+2)*(1/(d+2))=1:=by grind
 have f:d*(d+2)*(2/(d*(d+2)))=2:=by have h':0<d*(d+2):=OrderedRing.mul_pos h (by grind);grind
 change (d+1)*(1/d+1/(d+2))=2+2/(d*(d+2))
 have hn:d≠0:=by grind
 have hm:d+2≠0:=by grind
 grind
theorem tail_telescopes (n:Nat):tail (R:=R) n=1/(dim n:R)-1/((dim n:R)+2):=by
 have h:=dpos (R:=R) n
 have w:=neighbor_read (R:=R) n
 dsimp [neighbor] at w
 have a:(dim n:R)*(1/dim n)=1:=by grind
 have b:((dim n:R)+2)*(1/(dim n+2))=1:=by grind
 grind
/-- The sum of positive tails is 3/2; alternating tails starting at
actual n=1 have limit −1/2. This works with either physical central sign. -/
theorem signed_boundary (p:R)(square:p*p=1)(k:Nat):
 ssum (fun n=>sign p n*tail (R:=R) n) k =
 1+p/2-sign p k*(1/(dim k:R))-sign p (k+1)*(1/((dim k:R)+1)):=by
 induction k with
 | zero=>simp only [ssum,sign,dim,count];grind
 | succ k ih=>
   rw [ssum,ih,tail_telescopes]
   have h:sign p (k+2)=sign p k:=by simp only [sign];grind
   rw [h]
   simp only [dim,count];grind
def Z (p:R)(a:Nat→R)(k:Nat):R:=1+ssum (fun n=>sign p (n+1)*a (n+1)) k
def T (p:R)(a:Nat→R)(k:Nat):R:=p*(1/2+ssum (fun n=>sign p (n+1)*a (n+1)*neighbor n) k)
def D (p:R)(a:Nat→R)(k:Nat):R:=2*Z p a k-T p a k
/-- Exact cutoff formula without interchanging an infinite sum and a limit.
p = +1 gives no partition contribution, p = −1 gives four times Z. -/
theorem curvature_rows (p:R)(a:Nat→R)(k:Nat):
 D p a k=2*(1-p)*Z p a k+3*p/2
  -p*ssum (fun n=>sign p (n+1)*a (n+1)*tail n) k:=by
 have e:ssum (fun n=>sign p (n+1)*a (n+1)*neighbor n) k =
  2*ssum (fun n=>sign p (n+1)*a (n+1)) k+
  ssum (fun n=>sign p (n+1)*a (n+1)*tail n) k:=by
  induction k with
  | zero=>dsimp [ssum];grind
  | succ k ih=>simp only [ssum];rw [ih,neighbor_read];grind
 dsimp only [D,T,Z];rw [e];grind
/-- With Casimir n(n+2)/4 in the exponent, differentiating a positively
weighted tail cancels *all* n-dependence in its coefficient. -/
theorem heat_derivative_row (x:R)(n:Nat):(-((c n:R)/4)*x)*tail n= -x/2:=by
 have h:=cpos (R:=R) n
 have eq:(c n:R)*(2/c n)=2:=by grind
 dsimp [tail];grind
#print axioms neighbor_read
#print axioms signed_boundary
#print axioms curvature_rows
#print axioms heat_derivative_row
end LQG.Kinematics.TorusHeatRows

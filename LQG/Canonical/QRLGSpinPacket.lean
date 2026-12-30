import Std
namespace LQG.Canonical.QRLGPacket
open Lean.Grind Std
/-- Actual finite packet envelope: repeatedly add a forward lattice shift. -/
def coeff:Nat→Int→Int
 | 0,j=>if j=0 then 1 else 0
 | n+1,j=>coeff n j+coeff n (j-1)
/-- Conjugate ladder at a chosen spectral shift. -/
def lower:Nat→(Int→Int)→Int→Int
 | 0,f,j=>f j
 | n+1,f,j=>lower n f j+lower n f (j+1)
theorem overlap(m n:Nat)(k:Int):lower m (coeff n) k=coeff (m+n) ((m:Int)+k):=by
 induction m generalizing k with
 | zero=>simp [lower]
 | succ m ih=>
   have e:((m+1:Nat):Int)+k=(m:Int)+(k+1):=by omega
   have v:((m+1:Nat):Int)+k-1=(m:Int)+k:=by omega
   rw [lower,ih,ih,show (m+1)+n=(m+n)+1 by omega,coeff,v,e];omega
theorem nn(n:Nat)(j:Int):0≤coeff n j:=by
 induction n generalizing j with
 | zero=>simp only [coeff];split <;>omega
 | succ n ih=>rw [coeff];have a:=ih j;have b:=ih (j-1);omega
theorem positive(n j:Nat)(h:j≤n):0<coeff n (j:Int):=by
 induction n generalizing j with
 | zero=>have e:j=0:=by omega
         subst j;decide
 | succ n ih=>cases j with
              | zero=>rw [coeff];have a:=ih 0 (by omega);have b:=nn n (((0:Nat):Int)-1);omega
              | succ j=>rw [coeff,show ((j+1:Nat):Int)-1=(j:Int) by omega];have a:=ih j (by omega);have b:=nn n ((j+1:Nat):Int);omega
/-- Adjacent *unnormalized* binomial coefficients, including endpoints where a term is zero. -/
theorem ratio(n:Nat)(j:Int):(j+1)*coeff n (j+1)=((n:Int)-j)*coeff n j:=by
 induction n generalizing j with
 | zero=>by_cases a:j=0
         · subst j;decide
         · by_cases b:j+1=0
           · rw [b];simp [coeff,a]
           · simp [coeff,a,b]
 | succ n ih=>
   have p:=ih j;have q:=ih (j-1)
   rw [show j-1+1=j by omega] at q
   simp only [coeff,show j+1-1=j by omega,Int.natCast_succ];grind
/-- Four entries needed by the quarter-angle Lorentzian curvature stencil. -/
theorem four(n:Nat):let m: Int:=n;let a:=coeff (n+n);let c:=fun (k:Int)=>a (m+k);
 (m+1)*c 1=m*c 0 ∧ (m+2)*c 2=(m-1)*c 1 ∧ (m+3)*c 3=(m-2)*c 2 ∧ (m+4)*c 4=(m-3)*c 3:=by
 dsimp only
 have p:=ratio (n+n) (n:Int);have q:=ratio (n+n) ((n:Int)+1)
 have r:=ratio (n+n) ((n:Int)+2);have s:=ratio (n+n) ((n:Int)+3)
 have e:((n+n:Nat):Int)=(n:Int)+(n:Int):=by omega
 rw [e] at p q r s
 simp only [Int.add_zero,show (n:Int)+1+1=(n:Int)+2 by omega,show (n:Int)+2+1=(n:Int)+3 by omega,show (n:Int)+3+1=(n:Int)+4 by omega] at *
 constructor
 · grind
 constructor
 · grind
 constructor <;>grind
#print axioms overlap
#print axioms ratio
#print axioms four
end LQG.Canonical.QRLGPacket

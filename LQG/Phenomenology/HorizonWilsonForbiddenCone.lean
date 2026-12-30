import Std
/-! Exact all-power lattice cone for the actual three-band Wilson
operators. A classically forbidden interval can be cut out without
changing the central return moment, until a path can reach its border. -/
namespace LQG.Phenomenology.HorizonWilsonForbiddenCone
open Std Lean.Grind
variable {R:Type} [CommRing R]
abbrev Row (R:Type):=Int→R×R×R
def run (r:Row R)(f:Int→R):Nat→Int→R
| 0,j=>f j
| n+1,j=>(r j).1*run r f n (j-1)+(r j).2.1*run r f n j+
    (r j).2.2*run r f n (j+1)
theorem locality (r s:Row R)(f:Int→R)(n:Nat)(j:Int)
    (eqr:∀i:Int,j-(n:Int)≤i→i≤j+(n:Int)→r i=s i):run r f n j=run s f n j:=by
  induction n generalizing j with
  | zero=>rfl
  | succ n ih=>
    have eqj:=eqr j (by omega) (by omega)
    have a:=ih (j-1) (by intro i l h;exact eqr i (by omega) (by omega))
    have b:=ih j (by intro i l h;exact eqr i (by omega) (by omega))
    have c:=ih (j+1) (by intro i l h;exact eqr i (by omega) (by omega))
    simp only [run,eqj,a,b,c]
/-- Zero-energy continuant for a Jacobi chain after the real phase
change on the purely imaginary skew off-diagonal. -/
def detZero (z:Nat→R):Nat→R
| 0=>1
| 1=>0
| n+2 => -(z n)^2*detZero z n
def pairMul (z:Nat→R):Nat→R
| 0=>1
| n+1=> -(z (2*n))^2*pairMul z n
theorem even_chain (z:Nat→R)(n:Nat):detZero z (2*n)=pairMul z n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have h:2*(n+1)=2*n+2:=by omega
    rw [h];simp only [detZero,pairMul,ih]
theorem odd_chain (z:Nat→R)(n:Nat):detZero z (2*n+1)=0:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have h:2*(n+1)+1=(2*n+1)+2:=by omega
    rw [h];simp only [detZero,ih];grind
end LQG.Phenomenology.HorizonWilsonForbiddenCone
#print axioms LQG.Phenomenology.HorizonWilsonForbiddenCone.locality
#print axioms LQG.Phenomenology.HorizonWilsonForbiddenCone.even_chain

import Std.Tactic
/-! Fourier selection of a real cyclic necklace with one AL spin
impurity, and matrix units generated after rigging with a mobile
matter position.  Powers are finite to avoid dividing by a possibly
vanishing Fourier character. -/
namespace LQG.Kinematics.RelationalNecklace
open Lean.Grind
variable {R:Type}[CommRing R]
def pow (x:R):Nat→R
 | 0=>1
 | n+1=>x*pow x n
theorem powers (x:R)(m n:Nat):pow x (m+n)=pow x m*pow x n:=by
 induction n with
 | zero=>dsimp [pow];grind
 | succ n ih=>rw [show m+(n+1)=(m+n)+1 by omega];dsimp [pow];rw [ih];grind
def characterSum (x:R):Nat→R
 | 0=>0
 | m+1=>characterSum x m+pow x m
theorem cyclic_sum (x:R)(m:Nat):
 (x-1)*characterSum x m=pow x m-1:=by
 induction m with
 | zero=>dsimp [pow,characterSum];grind
 | succ m ih=>dsimp [pow,characterSum];grind
theorem actual_impurity_shift (z gap:R)(ell r k:Nat):
 gap*pow z (ell*k)*pow z (r*k)=gap*pow z ((r+ell)*k):=by
 rw [Nat.add_mul,powers];grind
def doubledCasimir (d:Int):Int:=d*(d+2)
theorem separated_real_spins (a b:Int):
 doubledCasimir b-doubledCasimir a=(b-a)*(b+a+2):=by
 dsimp [doubledCasimir];grind
def shift (s:Int)(f:Int→R)(i:Int):R:=f (i-s)
def select (s:Int)(f:Int→R)(i:Int):R:=if i=s then f i else 0
theorem physical_matrix_unit (n m:Int)(f:Int→R)(i:Int):
 shift (n-m) (select m f) i=if i=n then f m else 0:=by
 dsimp [shift,select];by_cases h:i=n
 · subst i
   have hn:n-(n-m)=m:=by omega
   simp [hn]
 · have hh:i-(n-m)≠m:=by omega
   simp [hh,h]
#print axioms cyclic_sum
#print axioms actual_impurity_shift
#print axioms physical_matrix_unit
end LQG.Kinematics.RelationalNecklace


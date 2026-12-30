import Std.Tactic
/-! The actual charged one-circle radial polynomial is the Jth
derivative of U_d(x) multiplied by sin(theta)^J. Work with its
ordinary integer monomial coefficients. This proves the orbital
spin threshold and the lowest surviving channel for all charges. -/
namespace LQG.Kinematics.HallSourceRadial
open Lean.Grind
/-- Coefficients of U_0=1, U_1=2x, U_(d+2)=2x U_(d+1)−U_d. -/
def coef : Nat→Nat→Int
 | 0,0=>1
 | 0,_+1=>0
 | 1,0=>0
 | 1,1=>2
 | 1,_+2=>0
 | d+2,0=> -coef d 0
 | d+2,k+1=>2*coef (d+1) k-coef d (k+1)
theorem finite_and_leading (d:Nat):
 (∀k,d<k→coef d k=0) ∧ coef d d=2^d:=by
 induction d using Nat.strongRecOn with
 | ind d ih=>
   cases d with
   | zero=>
     constructor
     · intro k hk;cases k <;>simp_all [coef]
     · decide
   | succ d=>
     cases d with
     | zero=>
       constructor
       · intro k hk
         have f:k=(k-2)+2:=by omega
         rw [f];rfl
       · decide
     | succ n=>
       have a:=ih n (by omega)
       have b:=ih (n+1) (by omega)
       constructor
       · intro k hk
         cases k with
         | zero=>omega
         | succ k=>
           change 2*coef (n+1) k-coef n (k+1)=0
           rw [a.1 (k+1) (by omega),b.1 k (by omega)];decide
       · change 2*coef (n+1) (n+1)-coef n (n+2)=_
         rw [b.2,a.1 (n+2) (by omega)];grind
/-- Ordinary derivative on monomial series, iterated J times. -/
def jet (p:Nat→Int):Nat→Nat→Int
 | 0,k=>p k
 | j+1,k=>((k+1:Nat):Int)*jet p j (k+1)
def rising (k:Nat):Nat→Int
 | 0=>1
 | j+1=>rising k j*((k+j+1:Nat):Int)
theorem rise_shift (k j:Nat):rising k (j+1)=((k+1:Nat):Int)*rising (k+1) j:=by
 induction j with
 | zero=>simp only [rising];grind
 | succ j ih=>
   change rising k (j+1)*_=((k+1:Nat):Int)*(rising (k+1) j*_)
   rw [ih]
   have e:k+(j+1)+1=(k+1)+j+1:=by omega
   rw [e];grind
theorem actual_derivative (p:Nat→Int)(j k:Nat):
 jet p j k=rising k j*p (k+j):=by
 induction j generalizing k with
 | zero=>simp only [jet,rising,Nat.add_zero];grind
 | succ j ih=>
   rw [jet,ih,rise_shift]
   rw [show (k+1)+j=k+(j+1) by omega];grind
theorem charged_floor (d j:Nat)(h:d<j)(k:Nat):jet (coef d) j k=0:=by
 rw [actual_derivative,(finite_and_leading d).1 (k+j) (by omega)];grind
theorem first_charged (j:Nat):
 jet (coef j) j 0=rising 0 j*2^j:=by
 rw [actual_derivative,Nat.zero_add,(finite_and_leading j).2]
theorem radial_gap (d j:Int):d*(d+2)-j*(j+2)=(d-j)*(d+j+2):=by grind
#print axioms finite_and_leading
#print axioms charged_floor
#print axioms first_charged
end LQG.Kinematics.HallSourceRadial

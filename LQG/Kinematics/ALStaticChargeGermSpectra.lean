import Std.Tactic
/-! Static SU(2) matter in a true germ-sector Gauss vertex. The
Casimir minimum at fixed number of directions is discrete, not
the continuous Jensen bound. One small loop can screen ANY
integer remainder of a source in the length-weighted sector. -/
namespace LQG.Kinematics.ElectricChargeFloors
open Lean.Grind
/-- Twice-spin triangle and central-parity conditions. -/
def couples (a b c:Nat):Prop:=a≤b+c ∧ b≤a+c ∧ c≤a+b ∧ (a+b+c)%2=0
theorem local_integer (k:Nat):couples k k (2*k):=by dsimp [couples];omega
theorem residual_half (k:Nat):couples (2*k) 1 (2*k+1):=by dsimp [couples];omega
theorem half_chain (n:Nat):couples n 1 (n+1):=by dsimp [couples];omega
def c4 (n:Int):Int:=n*(n+2)
theorem supporting (m n:Int):
 (2*m+3)*n-m*(m+1)≤c4 n:=by
 by_cases h:n≤m
 · have z:=Int.mul_nonneg (show 0≤m-n by omega) (show 0≤m-n+1 by omega)
   dsimp [c4];grind
 · have z:=Int.mul_nonneg (show 0≤n-m by omega) (show 0≤n-m-1 by omega)
   dsimp [c4];grind
def count:List Int→Int | []=>0 | _::ns=>1+count ns
def spin:List Int→Int | []=>0 | n::ns=>n+spin ns
def energy:List Int→Int | []=>0 | n::ns=>c4 n+energy ns
theorem all_directions (ns:List Int)(m:Int):
 (2*m+3)*spin ns-count ns*m*(m+1)≤energy ns:=by
 induction ns with
 | nil=>dsimp [count,spin,energy];grind
 | cons n ns ih=>
   have lo:=supporting m n
   dsimp only [count,spin,energy];grind
theorem balanced (d r m:Int):
 (d-r)*c4 m+r*c4 (m+1)=(2*m+3)*(d*m+r)-d*m*(m+1):=by dsimp [c4];grind
theorem split_floor (n:Nat):3*n≤n*(n+2):=by
 by_cases h:n=0
 · subst n;decide
 · have z:=Nat.mul_le_mul (Nat.le_refl n) (show 3≤n+2 by omega)
   omega
theorem equality (m n:Int):c4 n=(2*m+3)*n-m*(m+1) ↔ n=m ∨ n=m+1:=by
 have id:c4 n-((2*m+3)*n-m*(m+1))=(n-m)*(n-m-1):=by dsimp [c4];grind
 constructor
 · intro h
   have z:(n-m)*(n-m-1)=0:=by rw [←id,h];omega
   rcases Int.mul_eq_zero.mp z with z|z <;>omega
 · rintro (rfl|rfl) <;>dsimp [c4] <;>grind
#print axioms local_integer
#print axioms all_directions
#print axioms balanced
#print axioms equality
end LQG.Kinematics.ElectricChargeFloors

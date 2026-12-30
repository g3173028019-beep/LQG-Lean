import Std.Tactic
/-! Doubled nonnegative spin labels in the genuine up/down area
channel. Four times the dimensionless local area is the square
root of rad. The input t≤u+d is the SU(2) triangle upper bound,
not a lower bound on area. -/
namespace LQG.Kinematics.ChargedSurface
open Lean.Grind
def rad (u d t:Nat):Int:=
 2*(u:Int)*(u+2)+2*(d:Int)*(d+2)-(t:Int)*(t+2)
theorem lower (u d t:Nat)(tri:t≤u+d):
 ((u:Int)-(d:Int))^2+2*((u:Int)+(d:Int))≤rad u d t:=by
 have z:(t:Int)≤(u:Int)+(d:Int):=by omega
 have pos:0≤((u:Int)+(d:Int)-(t:Int))*((u:Int)+(d:Int)+(t:Int)+2):=
   Int.mul_nonneg (by omega) (by omega)
 dsimp [rad];grind
private theorem sqnn (u d:Nat):0≤((u:Int)-(d:Int))^2:=by
 by_cases h:(u:Int)≤d
 · have v:=Int.mul_nonneg (show 0≤(d:Int)-u by omega) (show 0≤(d:Int)-u by omega)
   grind
 · have v:=Int.mul_nonneg (show 0≤(u:Int)-d by omega) (show 0≤(u:Int)-d by omega)
   grind
theorem positive_crossing (u d t:Nat)(T:t≤u+d)(h:0<u+d):3≤rad u d t:=by
 have k:=lower u d t T;have z:=sqnn u d
 by_cases h':2≤u+d
 · omega
 · have e:(u=0 ∧ d=1) ∨ (u=1 ∧ d=0):=by omega
   rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp at k <;> omega
theorem both_odd (u d t:Nat)(T:t≤u+d)(x:u%2=1)(y:d%2=1):4≤rad u d t:=by
 have k:=lower u d t T;have z:=sqnn u d;omega
theorem both_even_positive (u d t:Nat)(T:t≤u+d)(h:0<u+d)(x:u%2=0)(y:d%2=0):
 8≤rad u d t:=by
 have k:=lower u d t T;have z:=sqnn u d
 by_cases h':4≤u+d
 · omega
 · have e:(u=0 ∧ d=2) ∨ (u=2 ∧ d=0):=by omega
   rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>simp at k <;>omega
theorem no_contact (u d t:Nat)(T:t≤u+d)(h:u+d=0):rad u d t=0:=by
 have a:u=0:=by omega
 have b:d=0:=by omega
 have c:t=0:=by omega
 rw [a,b,c];rfl
theorem sharp_labels:rad 1 1 2=4 ∧ rad 0 1 1=3 ∧ rad 2 0 2=8 ∧
 rad 1 1 0=12 ∧ rad 1 0 1=rad 0 1 1:=by decide
/-- With no tangent or surface-matter charge the up and down
totals must combine to spin zero. Then u=d and the radicand
reduces to the usual ordinary isolated-puncture expression. -/
theorem no_tangent (u:Nat):rad u u 0=4*(u:Int)*(u+2):=by dsimp [rad];grind
#print axioms lower
#print axioms both_even_positive
#print axioms sharp_labels
end LQG.Kinematics.ChargedSurface

import Lean
namespace LQG.SpinFoam.PhysicalWilsonLevelMixing
open Lean.Grind
def lower (k : Nat) := (k+1)^4
def upper (k : Nat) := (k+3)*k^3
theorem preference (k : Nat) : lower k=upper k+(k^3+6*k^2+4*k+1) := by unfold lower upper; grind only
theorem preference_pos (k : Nat) : upper k < lower k := by
 rw [preference]; omega
theorem oddsCross (k : Nat) :
 lower k*upper (k+1) = upper k*lower (k+1) +
 (k^6+15*k^5+63*k^4+113*k^3+91*k^2+29*k+4) := by
 unfold lower upper; grind only
theorem oddsStrict (k : Nat) : upper k*lower (k+1)<lower k*upper (k+1) := by rw [oddsCross]; omega
theorem firstCrossing : lower 1=16 ∧ upper 1=4 := by decide
variable {K : Type} [CommRing K]
theorem axialSum (a b u v : K) (p : u^2=1) (q : v^2=1) :
 (u*b+v*a)^2=(u*a+v*b)^2 := by
 have ha : u^2*a^2=a^2 := by rw [p];grind only
 have hb : u^2*b^2=b^2 := by rw [p];grind only
 have hc : v^2*a^2=a^2 := by rw [q];grind only
 have hd : v^2*b^2=b^2 := by rw [q];grind only
 grind only
#print axioms oddsStrict
end LQG.SpinFoam.PhysicalWilsonLevelMixing

import Lean
namespace LQG.SpinFoam.FusionCasimir
open Lean.Grind
theorem oppositeDiagonal {F : Type} [CommRing F] (a c i j : F) :
 a*(a+2)+c*(c+2)+2*(a-2*i)*(-c+2*j)-(a-c)^2 =
  2*(a+c)+4*a*j+4*c*i-8*i*j := by grind only
theorem ladderSquared (a c i j D k : Nat) (ha : a≤D) (hc : c≤D) (hk : i+j≤k) :
 ((a-i)*(i+1))*((c-j)*(j+1)) ≤ (D*(k+1))*(D*(k+1)) := by
 apply Nat.mul_le_mul
 · apply Nat.mul_le_mul <;> omega
 · apply Nat.mul_le_mul <;> omega
theorem oppositeGap (j lo margin : Nat) (h : lo+margin ≤ j) :
 margin*j ≤ j*(j+2)-lo*lo := by
 have t : lo*j+margin*j ≤ j*j := by simpa [Nat.add_mul] using Nat.mul_le_mul_right j h
 have s : lo*lo ≤ lo*j := Nat.mul_le_mul_left lo (by omega)
 have q : j*j ≤ j*(j+2) := Nat.mul_le_mul_left j (by omega)
 omega
theorem sixFaceStretched (u v b : Nat) (h : v≤u) :
 (u+v+b = u+v+b) ∧ u = v+(u-v) ∧ u+v+(u+v+b)+b=2*(u+v+b) ∧
 u+v+(u-v)=2*u := by omega
#print axioms oppositeDiagonal
#print axioms ladderSquared
#print axioms oppositeGap
#print axioms sixFaceStretched
end LQG.SpinFoam.FusionCasimir

import Std
namespace LQG.SpinFoam.CrossingShapeCore
structure M where
 a : Int
 b : Int
 c : Int
 d : Int
 deriving DecidableEq, Repr
private def mul (x y : M) : M :=
 ⟨x.a*y.a+x.b*y.c,x.a*y.b+x.b*y.d,x.c*y.a+x.d*y.c,x.c*y.b+x.d*y.d⟩
private def sub (x y : M) : M := ⟨x.a-y.a,x.b-y.b,x.c-y.c,x.d-y.d⟩
private def spin12 : M := ⟨0,0,0,2⟩
private def twiceSpin23 : M := ⟨3,3,1,1⟩
private def twiceComm := sub (mul spin12 twiceSpin23) (mul twiceSpin23 spin12)
theorem twiceCommSquare : mul twiceComm twiceComm=⟨-12,0,0,-12⟩ := by decide
def evenRank : Nat → Nat
 | 0 => 1
 | n+1 => evenRank n + (4*(n+1)+1)
theorem exactEvenSchmidtRank (n : Nat) : evenRank n=(n+1)*(2*n+1) := by
 induction n with
 | zero => rfl
 | succ n ih =>
  simp only [evenRank,ih,Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega
theorem bernsteinRatio (r l : Nat) :
 (r+l+1)*(r+l+2)=(r+1)*(r+l+l+2)+l*(l+1) := by
 simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
 rw [Nat.mul_comm l r]
 omega
#print axioms exactEvenSchmidtRank
#print axioms bernsteinRatio
end LQG.SpinFoam.CrossingShapeCore

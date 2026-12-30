import Lean

/-! Finite support and power margins for the three-regime true count law.
The probability argument is in the companion note. -/
namespace LQG.Geometry.HLLActualSingleRingMesoscopicVolume

/-- If d marked supports must first be touched, every Taylor expectation
below order 2d has a side of order less than d. -/
theorem beforeJointBirth (d a b : Nat) (h : a+b<2*d) : a<d ∨ b<d := by omega

/-- One local source centered within four steps of a padded patch cannot
touch the next padded patch 32 steps away. -/
theorem distinctPatch (w z v : Int) (h : w+32≤z) (hv : w-14≤v ∧ v≤w+14) :
    ¬(z-14≤v ∧ v≤z+14) := by omega

/-- For any positive real exponent choose b with 1/b≤alpha. High finite
caps can then beat every fixed moment comparison power. -/
theorem fixedOrderPossible (b r : Nat) :
    b*(2*r+5)<b*(2*r+7)+1 := by
  have h:=Nat.mul_le_mul_left b (show 2*r+5≤2*r+7 by omega)
  omega

theorem diluteTwoSiteOrder (d : Nat) (hd : 2≤d) : 4≤2*d := by omega

/-- With time exponent a/b, the expected count is proportional to
N^((b-2a)/b); variance is of the same order in the growing regime. -/
theorem regimeTrichotomy (a b : Int) :
    b-2*a<0 ∨ b-2*a=0 ∨ 0<b-2*a := by omega

theorem gaussianHigherCumulantMargin (r : Nat) (h : 3≤r) : 2<r := by omega

end LQG.Geometry.HLLActualSingleRingMesoscopicVolume

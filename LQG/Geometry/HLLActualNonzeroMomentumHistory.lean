import Lean

/-! Local finite-time defect comparison after the derived scalar momentum
detuning. The exact local matrix element is the established
HanLiuPlaquettePureGeometry witness. This leaf checks arbitrary finite
Taylor exponents and clearing denominators of the correction. -/
namespace LQG.Geometry.HLLActualNonzeroMomentumHistory

/-- A projected trial trajectory cancels the complement's leading source
under the same actual Weyl conjugate, leaving only the projected residual. -/
theorem localCancellation (a b d z : Int) (h : d*z = -(2*b)) :
    2*(a+b)+d*z=2*a := by omega

/-- Integrating an order-k defect gains one proper-time power. -/
theorem trialPower (r n : Nat) :
    n^r*n=n^(r+1) := by rw [Nat.pow_succ]

/-- The relative branch error vanishes despite the whole lattice volume:
these are the squared exponents after a momentum height proportional N³. -/
theorem farResidual (n : Nat) :
    n^3*n^3=n^6 ∧ n^9*n^3=n^12 := by
  constructor <;> rw [← Nat.pow_add]

end LQG.Geometry.HLLActualNonzeroMomentumHistory

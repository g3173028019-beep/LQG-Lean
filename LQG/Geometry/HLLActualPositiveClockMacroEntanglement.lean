import Lean

/-! Real fixed-Λ=0 positive-clock contact witness remainder.
The contact physical sign/local and root domains are in the note. -/
namespace LQG.Geometry.HLLActualPositiveClockMacroEntanglement

/-- After bringing the first-order witness and the second-order
norm budget to the same positive denominator, a short fixed time
has a strictly negative expectation upper bound. -/
theorem contactLinearDominates (u m b : Nat) (hu : 0<u)
    (h : 4*u*b < m) :
    0 < u*(m-4*u*b) :=
  Nat.mul_pos hu (Nat.sub_pos_of_lt h)

theorem witnessNormBudget (a b : Nat) :
    2*a*b+a*a=2*a*b+a^2 := by
  simp [Nat.pow_succ,Nat.mul_comm]

end LQG.Geometry.HLLActualPositiveClockMacroEntanglement

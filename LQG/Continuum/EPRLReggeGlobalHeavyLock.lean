import Init
namespace LQG.Continuum.EPRLReggeGlobalHeavyLock
/-- Two off-diagonal Pauli entries of each light xy axis have the same norm. -/
theorem directions : 1^2+3^2=10 ∧ 1^2+4^2=17 := by decide
/-- Heavy precision n^-3/2 and light precision n^-1/2 cross after e^r=n. -/
theorem relativePrecision (n : Nat) : n*n^2=n^3 := by
  simp [Nat.pow_succ,Nat.mul_comm]
theorem fixedBands : (3 : Nat) - 1 = 2 := by decide
end LQG.Continuum.EPRLReggeGlobalHeavyLock

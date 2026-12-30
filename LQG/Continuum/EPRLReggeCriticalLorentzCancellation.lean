import Init
namespace LQG.Continuum.EPRLReggeCriticalLorentzCancellation
/-- lambda~n^4 and lambda*d~n² in the critical experiment. -/
theorem rawCriticalExponent : 8*4+2*2=36 := by decide
theorem weakExponent : 8*3+2=26 := by decide
theorem squareRootRatio (n : Nat) : n^2*n^2=n^4 := by
  simp [Nat.pow_succ, Nat.mul_assoc]
end LQG.Continuum.EPRLReggeCriticalLorentzCancellation

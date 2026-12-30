import Lean

namespace LQG.Canonical.GTHLLOrderingZeroSeparation
theorem fourthRootBound : (3000:Nat)<8^4 := by decide +kernel
theorem interpolation : (208:Nat)*3001^12*10^13<10^58 := by decide +kernel
theorem rowMargin : (2899494:Nat)>1700^2 := by decide +kernel
/-- Multiply by 10^8: exact state coefficient and root approximations
cost less than four in the original open coframe norm. -/
theorem totalNormError :
    (16:Nat)*204*100000+8*739<4*10^8 := by decide +kernel
theorem positiveResidual : (1700:Nat)>4 ∧ 1700-4=1696 := by decide +kernel
end LQG.Canonical.GTHLLOrderingZeroSeparation

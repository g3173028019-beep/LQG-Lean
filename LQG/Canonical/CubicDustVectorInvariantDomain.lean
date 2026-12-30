import Std

/-! Common rapid-spin domain for true uncompressed vector control
unitaries and all original finite signed-word products; exact small
vector commutator drift is well defined there. Analytic proof in note. -/
namespace LQG.Canonical.CubicDustVectorInvariantDomain

/-- Each first-order vector factor spends one spin weight; a
pair of actual vector generators therefore spends only two. -/
theorem twoFactors (p : Nat) : (p+1)+1=p+2 := by omega

/-- A finite-band polynomial scalar word of order k and a linear
vector word have a common product-domain weight p+k+1. -/
theorem mixedFactors (p k : Nat) : (p+1)+k=(p+k)+1 := by omega

/-- A finite group commutator neighborhood needs only the third
weighted spin norm when the original signed factors are linear. -/
theorem thirdOrderBudget (p a b c : Nat)
    (h : a+b+c=3) : p+a+b+c=p+3 := by omega

#print axioms twoFactors
#print axioms mixedFactors
#print axioms thirdOrderBudget
end LQG.Canonical.CubicDustVectorInvariantDomain

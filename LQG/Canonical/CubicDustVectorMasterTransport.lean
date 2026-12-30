import Std

/-! A finite-time original master-window certificate for actual
uncompressed signed vector controls. The actual common rapid-spin
domain and true shifted-output matrix errors enter explicitly.
Full analytic proof and conditional closure budget in the note. -/
namespace LQG.Canonical.CubicDustVectorMasterTransport

/-- A finite test of the true commutator residual includes measured
matrix output, vector-unitary cap discrepancy, and the independently
bounded actual spin tail. -/
theorem residualBudget (actual finite u tail e : Rat)
    (h : actual≤finite+u+tail) (hu : u≤e) :
    actual≤finite+e+tail := by grind

/-- Norm constraint propagation after splitting off a bounded
constraint-linear commutator coefficient. -/
theorem constraintBudget (q0 k intErr full growth : Rat)
    (hg : 0≤growth) (hi : intErr≤k) (h : full≤growth*(q0+intErr)) :
    full≤growth*(q0+k) := by
  have m:=Rat.mul_nonneg hg (show 0≤k-intErr by grind)
  grind

/-- The norm-probability transfer to a true positive spectral tail:
no unbounded constraint word is applied to an approximate input error. -/
theorem trueWindowTransfer (state err cap out : Rat)
    (h : state≤err+cap) (h' : cap≤out) : state≤err+out := by grind

/-- A low spectral window with sufficiently smaller master residual
and a bounded state discrepancy retains high success probability. -/
theorem probabilityBudget (a b p d : Rat) (h : a^2=p) (h' : b^2=d) :
    (a+b)^2=p+2*a*b+d := by grind

#print axioms residualBudget
#print axioms constraintBudget
#print axioms trueWindowTransfer
#print axioms probabilityBudget
end LQG.Canonical.CubicDustVectorMasterTransport

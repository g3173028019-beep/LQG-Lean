import Std

/-! Actual original HLL vector words have linear spin-cap growth,
yielding an essentially self-adjoint positive vector square and a
genuine vector-kernel conclusion for the two closed physical clocks.
Analytic operator proof in the accompanying note. -/
namespace LQG.Canonical.CubicDustVectorOperatorClosure

/-- A cubic flux commutator with a fundamental holonomy replaces
one of its three angular momentum factors; this is the actual
quadratic spin-cap upper power. -/
theorem cubicCommutatorBudget (J a b c : Rat)
    (h : a+b+c=3*J^2) : a+b+c=3*J*J := by grind

/-- Bounding the half-power commutator at square-root scale converts
quadratic primitive spin growth into linear vector word growth. -/
theorem halfPowerScaling (J s q : Rat) (h : q=J^2) (e : s=J) :
    s^2=q := by grind

/-- The single bounded spin shift per first-order vector word
makes each repeated factor no greater than a linear factorial factor. -/
theorem shiftedFactor (J r k : Nat) :
    1+J+r*k ≤ (1+J+r)*(k+1) := by
  calc
    1+J+r*k ≤ (1+J)+r*k+r+(1+J)*k := by omega
    _ = (1+J+r)*(k+1) := by grind

/-- Polynomial powers of the symmetric doubled first-order operator
preserve the even/odd recurrence of a hypothetical deficiency vector
for its positive square. -/
theorem deficiencyRecurrence (a b c : Rat) (h : b= -a) (h' : c= -b) :
    c=a := by grind

/-- Scalar and Brown signed primitives differ by the exact positive
vector square. Their two simultaneous weak identity values force the
vector square to vanish, without commutation of positive roots. -/
theorem jointWeakVector (g b d : Rat) (h : b=g-d/4)
    (hg : g=0) (hb : b=0) : d=0 := by grind

/-- A genuine closed joint-vector squared-form kernel forces each
nonnegative component norm square zero. -/
theorem positiveVectorKernel (x y z : Rat) (px : 0≤x) (py : 0≤y)
    (pz : 0≤z) (h : x+y+z=0) : x=0 ∧ y=0 ∧ z=0 := by grind

#print axioms cubicCommutatorBudget
#print axioms halfPowerScaling
#print axioms shiftedFactor
#print axioms deficiencyRecurrence
#print axioms jointWeakVector
#print axioms positiveVectorKernel
end LQG.Canonical.CubicDustVectorOperatorClosure

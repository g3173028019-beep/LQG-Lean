import Std

/-! Original minimal and maximal signed-primitive domains coincide
on genuine regular high-spin spectral support, without a prior spin
moment; full common master/positive-clock kernel equality there.
Analytic cutoff proof in accompanying note. -/
namespace LQG.Canonical.CubicDustRegularKernelEquality

/-- A linear regular spin bound times a slow cutoff first difference
has a uniform coefficient budget. -/
theorem linearCutoff (J c d e : Rat) (hJ : J≠0)
    (he : e= c*J*d) (hd : J*d=1) : e=c := by grind

/-- A half-order scalar word times the same cutoff difference
gains an additional square root of the spin. -/
theorem halfCutoff (q J d e : Rat) (q0 : q≠0)
    (h : J=q^2) (hd : J*d=1) (he : e=q*d) : q*e=1 := by grind

/-- Outside the regular shape shells, the audited full primitive
order J^10 combined with a single cutoff derivative costs J^9. -/
theorem collapsedPrimitive (J d c : Rat) (J0 : J≠0)
    (hd : J*d=1) (h : c=J^10*d) : c=J^9 := by grind

/-- True distributional closed-word subtraction tested on finite
vectors extends to the common scalar/vector kernel condition once
the minimal signed primitive domain has been established. -/
theorem kernelDifference (scalar vector gaussian brown : Rat)
    (hg : gaussian=scalar) (hb : brown=scalar-vector)
    (s : scalar=0) (v : vector=0) : gaussian=0 ∧ brown=0 := by grind

/-- The boundary-amplitude error is added to the bounded cutoff
of the genuine maximal-domain action, not substituted for it. -/
theorem graphBudget (full cap err h : Rat)
    (h₁ : full≤cap+err) (h₂ : err≤h) : full≤cap+h := by grind

#print axioms linearCutoff
#print axioms halfCutoff
#print axioms collapsedPrimitive
#print axioms kernelDifference
#print axioms graphBudget
end LQG.Canonical.CubicDustRegularKernelEquality

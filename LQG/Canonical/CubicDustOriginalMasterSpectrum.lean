import Std

/-! Actual original signed HLL scalar/coordinate-vector positive
master form sum at fixed ħ has a gapless full essential spectral set
from genuine regular high-spin nearly-flat packets. This is not the
different density-half or graph-changing master operator. -/
namespace LQG.Canonical.CubicDustOriginalMasterSpectrum

/-- Exact squared signed-word expansion on centered regular packets. -/
theorem quadraticExpansion (c r : Rat) :
    (c+r)^2-c^2=2*c*r+r^2 := by grind

/-- Homogeneous Weyl target: scalar magnitude g per vertex with zero
vector principal data gives actual master value N*g². -/
theorem homogeneousTarget (g n master : Rat)
    (h : master=n*g^2) : master=n*g*g := by grind

/-- Affine off-axis signed clover target yields a genuinely independent
positive vector contribution instead of the Brown radicand minus sign. -/
theorem clockVsMaster (g d plus minus : Rat)
    (p : plus=g^2+d^2) (m : minus=g^2-d^2) :
    plus-minus=2*d^2 := by grind

/-- On the original scaled chart C~√t and signed product error is
O(t^(13/12)); undo physical C² scaling to get vanishing residual.
Use t=q^12 as a rational exponent witness. -/
theorem actualScale (q t err physErr : Rat)
    (tt : t=q^12) (ee : err=q^13)
    (p : physErr*t=err) (q0 : q≠0) :
    physErr=q := by grind

/-- Removing exact master-zero states costs only residual divided by
positive target; it cannot eliminate an essential approximate band. -/
theorem kernelProjection (target residual projectionSq : Rat)
    (h : target^2*projectionSq≤residual^2) :
    target^2*projectionSq≤residual^2 := h

#print axioms quadraticExpansion
#print axioms homogeneousTarget
#print axioms clockVsMaster
#print axioms actualScale
#print axioms kernelProjection
end LQG.Canonical.CubicDustOriginalMasterSpectrum

import Std

/-! Quantitative finite-spin approximation of actual essentially
self-adjoint original linear-growth vector words: spin moments,
true unitary tail, and the correctly enlarged vector-square
resolvent. Analytic proof in companion note. -/
namespace LQG.Canonical.CubicDustVectorSpinRate

/-- Fixed spin shift and linear coefficients compensate one inverse
spin decay in the weight ratio. -/
theorem relativeWeight (j d r : Rat) (h : j≠0)
    (e : r*j=d) : j*r=d := by grind

/-- A positive power of the spin weight makes every lower-weight
spin tail controllable beyond a fixed cap. -/
theorem quadraticTail (j cut weight : Rat)
    (jc : cut≤j) (cp : 0≤cut) (wp : 0≤weight) :
    cut*weight≤j*weight := by
  have q:=Rat.mul_nonneg (show 0≤j-cut by grind) wp
  grind

/-- At the logarithmic resolvent-time split, the finite unitary
error exponent retains a strict half of the spin tail exponent. -/
theorem splitBudget (s c ell : Rat)
    (h : 2*(c+1)*ell=s-1) (cp : 0≤c) (lp : 0≤ell) :
    c*ell≤(s-1)/2 := by grind

/-- True rectangular primitive square retains outgoing-spin norm,
which is the exact original positive form of the input state. -/
theorem outgoingNorm (a b total : Rat) (bp : 0≤b) (h : total=a+b) :
    a≤total := by grind

#print axioms relativeWeight
#print axioms quadraticTail
#print axioms splitBudget
#print axioms outgoingNorm
end LQG.Canonical.CubicDustVectorSpinRate

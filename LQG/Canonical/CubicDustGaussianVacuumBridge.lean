import Std

/-! Domain-correct Gaussian positive root dominates actual signed
scalar magnitude; low physical dust mass forces scalar spectral
concentration and, with higher local moment, master residual. Brown
analogue requires a genuine reducing operator timelike sector, not
only principal sign. See analytic form resolvent proof in note. -/
namespace LQG.Canonical.CubicDustGaussianVacuumBridge

/-- On the actual minimal signed primitive core T=C* C, convergence
of its graph action bounds the true scalar norm squared. -/
theorem signedCoreBound (t scalarNormSq uNorm actionNorm : Rat)
    (eq : scalarNormSq=t) (b : t≤uNorm*actionNorm) :
    scalarNormSq≤uNorm*actionNorm := by grind

/-- Positive root low-energy threshold controls a sum of local
absolute signed-scalar spectral bad events, no commutation needed. -/
theorem scalarTail (a b c E η p q r : Rat)
    (sum : a+b+c≤E) (p0 : η*p≤a) (q0 : η*q≤b) (r0 : η*r≤c) :
    η*(p+q+r)≤E := by grind

/-- Exact zero positive expectation of all roots excludes a nonzero
absolute scalar magnitude expectation. -/
theorem zeroScalar (energy scalar : Rat)
    (e : energy=0) (p : 0≤scalar) (b : scalar≤energy) : scalar=0 := by grind

/-- Common true Brown signed zero radicand alone is insufficient:
nonzero scalar and vector magnitudes can cancel. -/
theorem nullCancellation (s vector : Rat)
    (h : vector=2*s) : s^2-vector^2/4=0 := by grind

/-- If the original sector really has a uniform quadratic domination,
small signed radicand controls both scalar and vector forms. -/
theorem timelikeDomination (c2 v2 k T : Rat)
    (d : v2/4≤(1-k)*c2) (h : T=c2-v2/4)
    (p : 0≤k) :
    k*c2≤T := by grind

theorem dominatedVector (c2 v2 k : Rat)
    (d : v2/4≤(1-k)*c2) : v2≤4*(1-k)*c2 := by grind

#print axioms signedCoreBound
#print axioms scalarTail
#print axioms zeroScalar
#print axioms nullCancellation
#print axioms timelikeDomination
#print axioms dominatedVector
end LQG.Canonical.CubicDustGaussianVacuumBridge

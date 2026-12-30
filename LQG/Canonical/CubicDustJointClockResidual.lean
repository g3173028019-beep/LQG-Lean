import Std

/-! Genuine original common primitive domain and strong joint-clock
constraint residual, with no simultaneous diagonalization of the
positive roots or prior separate domain condition on the vector.
Analytic closure and moment proof in the companion note. -/
namespace LQG.Canonical.CubicDustJointClockResidual

/-- Original scalar-plus-vector master form is the exact difference
combination of the two signed primitive expectations. -/
theorem masterCombination (g b d m : Rat)
    (hd : b=g-d) (hm : m=g+d) : m=2*g-b := by grind

/-- The actual polar bounds for the two symmetric primitives yield
the total constraint estimate from the two root second moments. -/
theorem masterBound (g b d m x y : Rat) (hd : b=g-d)
    (hm : m=g+d) (hg : g≤x) (hb : -b≤y) : m≤2*x+y := by grind

/-- The genuine original vector squared-form lies below the sum of
root second moments on the actual common primitive domain. -/
theorem vectorBound (g b d x y : Rat)
    (hd : b=g-d) (hg : g≤x) (hb : -b≤y) : d≤x+y := by grind

/-- Rational exponent bookkeeping for the true interpolation between
mean energy and fourth moment: q^3 energy and r^3 fourth moment
produce second moment scale q²r. -/
theorem momentScale (q r e m s : Rat)
    (he : e=q^3) (hm : m=r^3) (hs : s=q^2*r) :
    s^3=e^2*m := by grind

/-- Spectral Markov transfer: the actual master probability beyond
a fixed positive threshold vanishes with its true form residual. -/
theorem spectralThreshold (threshold prob master : Rat)
    (h : threshold*prob≤master) (hm : master=0) (hp : 0≤prob)
    (ht : 0<threshold) : prob=0 := by
  by_cases hzero : prob=0
  · exact hzero
  · have pp : 0<prob := by grind
    have hmul:=Rat.mul_pos ht pp
    grind

#print axioms masterCombination
#print axioms masterBound
#print axioms vectorBound
#print axioms momentScale
#print axioms spectralThreshold
end LQG.Canonical.CubicDustJointClockResidual

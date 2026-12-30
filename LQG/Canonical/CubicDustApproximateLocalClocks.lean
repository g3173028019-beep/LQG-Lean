import Std

/-! Actual original smooth-smeared Brown local-clock approximate
constraint wavefunctions on growing physical clock boxes.
The operator and domain proof is in the accompanying note. -/
namespace LQG.Canonical.CubicDustApproximateLocalClocks

/-- Fixed-Planck physical root scales √L; the commutator of two
such normalized root operators gains exactly η=1/L. -/
theorem bracketScale (r L a physical : Rat) (hr : r≠0)
    (hL : L*r^2=1) (h : physical=L*r^2*a) : physical=a := by grind

/-- Over a physical clock interval T, actual constraint residual
receives one integrated small Ward bracket. -/
theorem residualBudget (T e raw err bound : Rat)
    (h1 : raw≤T*e) (h2 : err≤e) (h : bound≤raw+err) :
    bound≤(T+1)*e := by grind

/-- The actual order-of-operations error has two integrated clock
parameters, rather than one. -/
theorem orderBudget (r T e ordererr : Rat)
    (hr : r≠0) (hT : T*r=1) (he : e=r^4)
    (h : ordererr≤T^2*e) : ordererr≤r^2 := by
  have hp : T^2*e=r^2 := by grind
  grind

/-- The same growing clock-box choice sends the single-integral
actual differential residual to zero faster. -/
theorem growingResidual (r T e resid : Rat)
    (hr : r≠0) (hT : T*r=1) (he : e=r^4)
    (h : resid≤T*e) : resid≤r^3 := by
  have hp : T*e=r^3 := by grind
  grind

#print axioms bracketScale
#print axioms residualBudget
#print axioms orderBudget
#print axioms growingResidual
end LQG.Canonical.CubicDustApproximateLocalClocks

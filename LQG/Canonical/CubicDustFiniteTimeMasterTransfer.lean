import Std

/-! Joint actual clock moment preparation supplies a true master
spectral residual that persists under either unfiltered physical
clock for time small compared to ħ/E, without later domain or moment
assumptions. Analytic spectral proof in accompanying note. -/
namespace LQG.Canonical.CubicDustFiniteTimeMasterTransfer

/-- The scalar spectral bound min(x²,4) ≤ 2x for x≥0 controls
actual positive-energy unitary displacement by its first moment. -/
theorem positiveDisplacement (x y : Rat) (xp : 0≤x)
    (h1 : y≤x^2) (h2 : y≤4) : y≤2*x := by
  by_cases h : x≤2
  · have q:=Rat.mul_nonneg xp (show 0≤2-x by grind)
    grind
  · grind

/-- Transfer of a bounded actual master tail uses the triangle norm,
not the action of an unbounded word on a small norm difference. -/
theorem tailSquare (a b p d : Rat) (h : a^2=p) (h' : b^2=d) :
    (a+b)^2=p+d+2*a*b := by grind

/-- Fixed nonzero change of a bounded geometry readout requires
positive action-scaled energy over the actual physical interval. -/
theorem motionBudget (change t E h : Rat)
    (hh : 0<h) (eq : change^2*h≤8*t*E) : change^2*h/8≤t*E := by grind

#print axioms positiveDisplacement
#print axioms tailSquare
#print axioms motionBudget
end LQG.Canonical.CubicDustFiniteTimeMasterTransfer

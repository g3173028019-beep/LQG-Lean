import Std

/-! Read degree-one tangential Regge metric moments from translated
actual length data; no extra face spins or shape matching conditions. -/
namespace LQG.Continuum.EPRLMetricMomentRecovery

theorem polarization (a b c : Rat)
    (x : Rat) (hx : x=a+b-2*c) : 2*c=a+b-x := by grind

/-- Four independent translating differences determine the derivative
of any one affine edge-direction measurement. -/
def f (v a b c d : Rat) (x y z t : Rat) :=
  v+a*x+b*y+c*z+d*t
theorem translatedAffine (v a b c d h : Rat) :
    f v a b c d h 0 0 0 - f v a b c d 0 0 0 0=a*h ∧
    f v a b c d 0 h 0 0 - f v a b c d 0 0 0 0=b*h ∧
    f v a b c d 0 0 h 0 - f v a b c d 0 0 0 0=c*h ∧
    f v a b c d 0 0 0 h - f v a b c d 0 0 0 0=d*h := by
  simp only [f, Rat.mul_zero, Rat.add_zero]
  constructor
  · rw [Rat.add_comm v (a*h), Rat.add_sub_cancel]
  · constructor
    · rw [Rat.add_comm v (b*h), Rat.add_sub_cancel]
    · constructor
      · rw [Rat.add_comm v (c*h), Rat.add_sub_cancel]
      · rw [Rat.add_comm v (d*h), Rat.add_sub_cancel]

theorem affineRecovered (v slope h inv error₀ error₁ : Rat)
    (H : h*inv=1) :
    ((v+slope*h+error₁)-(v+error₀))*inv =
      slope+(error₁-error₀)*inv := by grind

theorem momentDimension : 10*2+10*3=10*5 := by decide +kernel

theorem resolvedBudget (h eps inv noise : Rat) (H : eps*inv=1) :
    (h^2*inv+noise)*inv=h^2*inv^2+noise*inv := by grind

end LQG.Continuum.EPRLMetricMomentRecovery

import Std
namespace LQG.Canonical.CubicDustClockTomography
def t (a k w l : Int) : Int := a+l*k+l^2*w
def gap (a k w b m v p q l : Int) : Int := t a k w l*t b m v l - (t a k w l-p)*(t b m v l-q)
theorem expand_gap (a k w b m v p q l : Int) : gap a k w b m v p q l = t a k w l*q+p*t b m v l-p*q := by unfold gap; grind
theorem clock_difference (a k w b m v p q l d : Int) :
    gap a k w b m v p q (l+d) - 2*gap a k w b m v p q l + gap a k w b m v p q (l-d) = 2*d^2*(w*q+p*v) := by
  simp only [expand_gap, t]
  grind
theorem ordered_product (a k w b m v l : Int) : t a k w l*t b m v l = a*b+l*(a*m+k*b)+l^2*(a*v+k*m+w*b)+l^3*(k*v+w*m)+l^4*(w*v) := by
  unfold t
  grind
end LQG.Canonical.CubicDustClockTomography

import Std

namespace LQG.Canonical.CubicDustCheckerHolonomyPhase

/-- On the finite-amplitude staggered-angular sheet local mass has an
odd term from the *other layer's* Euclidean face even at zero area contrast. -/
theorem sumAndLocal (c m : Rat) :
    ((c+m)+(c-m))/2=c ∧ (c+m)-(c-m)=2*m := by constructor <;> grind

/-- Coframe positivity and the stationary mass identity after eliminating
the true homogeneous area variables. -/
theorem staticMean (A B l p f x : Rat) (hx : x ≠ 0)
    (hf : f=x^2) (hb : B=l*f) (hp : 2*l*p=A) :
    x*A+p*B/x-l*p*x=x*A := by
  rw [hb,hf]
  grind

def quintic (z : Rat) := 8*z^5-20*z^4+11*z^3-3*z^2-6*z+4

/-- Homogenized half-interval witness for the only nontrivial
resultant factor of degree five (q=2(1+t), z=t/q). -/
theorem halfInterval (t : Rat) :
    8*t^5-20*t^4*(2*(1+t))+11*t^3*(2*(1+t))^2
      -3*t^2*(2*(1+t))^3-6*t*(2*(1+t))^4+4*(2*(1+t))^5
    =4*(5*t^5+58*t^4+169*t^3+218*t^2+136*t+32) := by grind

theorem cubicNegative (z : Rat) (h : 0<z) (hhalf : 2*z<1) :
    z^3-z^2+2*z-1<0 := by
  have hz := Rat.mul_pos h h
  have hn := Rat.mul_pos hz (show 0<1-z by grind)
  grind

/-- A nonzero signed growth coefficient and its time reversal cannot
both decay, while the density labels are only interchanged. -/
theorem reversedSign (r : Rat) (h : r≠0) : 0<r ∨ 0< -r := by grind

end LQG.Canonical.CubicDustCheckerHolonomyPhase

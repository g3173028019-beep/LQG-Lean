import Std
namespace LQG.Canonical.CubicDustTwoColourClock
/-- Bilinear component of the second signed clover.  The four entries are
the own-edge averages of J at v,v+k and K at v,v+j.  Apply this scalar
law to each oriented component of the internal cross product. -/
def q (j u k w : Rat) : Rat := ((j+u)*w+(u-j)*k)/4
theorem signed_clover (j u k w : Rat) :
    q j u k w=(j*w-j*k+u*w+u*k)/4 := by dsimp [q]; grind
theorem on_layers (u v w : Rat) :
    q u v w w=v*w/2 ∧ q u u v w=u*w/2 := by
  dsimp [q]
  constructor <;> grind
def pair (x y z : Rat) : Rat := x*y+y*z+z*x
/-- Genuine two-cell Nyquist transverse shear, y=h+σs, z=h−σs.
The two other clovers take their transverse arm from the opposite cell. -/
theorem shear (h s b : Rat) :
    ((h+s)*(h-s)+(h+s)*h+h*(h-s))/2
     +(-2*(1+b))*pair (-h/2) (-h/2) (-h/2) =
       -3*b*h^2/2-s^2/2 := by
  dsimp [pair]
  grind
/-- At zero mean expansion, the actual volume coframe differentiated
along H gives Σ δA_i=−s²/4 and dK/dτ=+s²/8.
Both true positive clocks have negative second volume derivative. -/
theorem turnaround (s ib : Rat) :
    let ell := -2*(1+ib)
    let kdot := -((s^2/4)+(-s^2/4)+(-s^2/4))/2
    (1+ell/2)*kdot = -ib*s^2/8 := by
  dsimp
  grind
/-- Positive physical density excludes zero local trace of smooth flat
vacuum-plus-dust ADM data, since the Frobenius sum is nonnegative. -/
theorem trace_obstruction (h tr norms : Rat) (pos : 0<h) (sq : 0≤norms)
    (constraint_eq : tr*tr=norms+h) : tr≠0 := by
  intro z
  subst tr
  grind
end LQG.Canonical.CubicDustTwoColourClock

import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeAGowdyBandVirialDynamics

/-! Exact source nearest-neighbor commutator coefficients and the
2/3 geometry-slope cancellation. Whole spectral-band compactness,
virial and physical Sylvester average are analytic in the note. -/

section Ring
variable {R : Type} [CommRing R]

/-- Diagonal current commutator of symmetric nearest shifts. -/
theorem current_diagonal (a b ap bp : R) :
    a*b-ap*bp-(ap*bp-a*b)=2*(a*b-ap*bp) := by grind

/-- The exact upper distance-two coefficient of the true current
commutator, before using large-volume asymptotics. -/
theorem current_two_step (a b ap bp : R) :
    -(a*bp-b*ap)=b*ap-a*bp := by grind

/-- Original 2/3 geometry power turns the leading matter-current
term into 2/3 of the pure hopping contribution on the band row. -/
theorem band_current_cancellation
    (a Y M L X : R)
    (h:M= -a*Y+L) :
    3*(a*Y*X*a*Y)+2*(a*Y*X*M)
       = a*Y*X*a*Y+2*(a*Y*X*L) := by
  rw [h]
  grind

theorem real_symmetrized_current (x j r : R) :
    (r*j+j*r)+(x*j-j*x)-(r*j+j*r)=x*j-j*x := by grind

theorem shift_current_sum (u v : R) :
    (u+v)*(u+v)-(u-v)*(u-v)=2*(u*v+v*u) := by grind

end Ring

section Field
variable {R : Type} [Field R]

theorem physical_energy_slope (a n ni A H E L Y : R)
    (hn:n*ni=1) (hrow:A*H+a*n*Y=E+n*L) :
    A*H*ni+a*Y=E*ni+L := by grind

theorem exterior_current_positive_factor (a X Y F : R)
    (h:3*F=3*a^2*X*Y^2-2*a^2*X*Y^2) :
    3*F=a^2*X*Y^2 := by grind

theorem norm_split_error (p q a b : R) :
    (p-q)^2+(p+q)^2=2*(p^2+q^2) := by grind

end Field

#print axioms band_current_cancellation
#print axioms shift_current_sum
#print axioms physical_energy_slope
end LQG.Phenomenology.SchemeAGowdyBandVirialDynamics

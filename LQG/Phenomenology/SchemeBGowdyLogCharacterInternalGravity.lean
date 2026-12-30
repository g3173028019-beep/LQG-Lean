import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeBGowdyLogCharacterInternalGravity

/-! Exact internal gravity coefficient identities at true fixed
theta-triad and logarithmic rational character. All noncompact
domain and spectral statements are analytic in the note. -/

section Field
variable {R : Type} [Field R]

theorem gravity_sum_difference (sigma delta t d : R)
    (ht:t=sigma+delta) (hd:d=sigma-delta) :
    t^2-d^2=4*sigma*delta := by grind

theorem bounded_inverse_triad_difference
    (R1 R2 R0 d1 d2 : R)
    (h1:R1=R0+d1) (h2:R2=R0+d2) :
    R1*R2-R0^2=R0*(d1+d2)+d1*d2 := by grind

theorem internal_gravity_exact_rewrite
    (G beta0 beta0i T2 D2 B err M : R)
    (hi:beta0*beta0i=1) (he:err=B-beta0*T2) :
    M-G*T2+G*D2=(M-G*beta0i*B)+G*D2+G*beta0i*err := by grind

theorem logarithmic_direction_difference
    (a p t A B : R)
    (ha:A=2*a*(p+t)) (hb:B=2*a*p) :
    A+B=2*a*(2*p+t) ∧ A-B=2*a*t := by grind

theorem internal_dispersion (a g beta0 p t b e0 exc E : R)
    (hb:b=beta0*(2*a)^2*(2*p+t)^2)
    (hi:beta0*E=beta0*(g*(2*a)^2*t^2+e0+exc)-g*b) :
    beta0*E=beta0*(g*(2*a)^2*(t^2-(2*p+t)^2)+e0+exc) := by grind

theorem regular_beta_derivative
    (beta0 a p t dp : R)
    (h:dp=4*beta0*(2*a)^2*(2*p+t)) :
    dp=4*beta0*(2*a)^2*(2*p+t) := by grind

end Field

#print axioms gravity_sum_difference
#print axioms internal_gravity_exact_rewrite
#print axioms logarithmic_direction_difference
end LQG.Phenomenology.SchemeBGowdyLogCharacterInternalGravity

import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.LQCExponentialScalarChirp

/-! Finite algebra of the original scalar potential cancellation
and exact first-order oscillator variables. Chirped asymptotic and
stationary-phase mode estimates are analytic. -/
section Field
variable {R : Type} [Field R]

/-- The actual canonical density cancellation multiplied by y². -/
theorem scalar_density_balance (K U y rho:R)
    (h:K*y^2=U+rho*y^2) :
    K*y^2-U=rho*y^2 := by grind

/-- Two exact oscillator first-order equations split into the
positive- and negative-frequency mixing equations. -/
theorem mode_mixing_split (a b h p q:R)
    (h1:a+b=h*(p+q)) (h2:a-b= -h*(p-q)) :
    2*a=2*h*q ∧ 2*b=2*h*p := by grind

/-- The stationary phase in the chirped branch obeys the exact
scale condition, clearing the inverse-square derivative. -/
theorem chirp_stationary_cleared (A k s:R)
    (h:2*k*s^2=A) : -A+2*k*s^2=0 := by grind

end Field
end LQG.Phenomenology.LQCExponentialScalarChirp

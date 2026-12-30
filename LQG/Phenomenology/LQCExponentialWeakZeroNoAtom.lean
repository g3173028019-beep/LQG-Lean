import Std.Tactic

/-! Finite identities behind exclusion of genuine L² zero eigenstates
for the original negative exponential, not a finite-volume spectral test. -/
namespace LQG.Phenomenology.ExponentialWeakZeroNoAtom
open Lean.Grind

section Algebra
variable {R : Type} [CommRing R]

/-- Append a link of conductance w, resistance s=w⁻¹, field difference
v to a chain with resistance r, energy b and cumulative field jump p.
This is a sum-of-squares certificate for the *weighted* discrete
Poincaré bound on the original n+1/2 links. -/
theorem resistance_deficit_step (r b p w s v : R) (inv : w*s=1) :
    r*w*((r+s)*(b+w*v^2)-(p+v)^2)=
      (r*w+1)*(r*b-p^2)+(r*w*v-p)^2 := by grind

/-- An anchor chosen in the dyadic tail does not require putting in
a boundary value at the first lattice volume. -/
theorem anchor_square (x y : R) :
   2*y^2+2*(x-y)^2-x^2=(x-2*y)^2 := by grind

/-- Time derivative of E0=||u||²+<u',H^(-1)u'>.
With p'=−Hu all undifferentiated terms cancel. -/
theorem inverse_energy_cancellation (udotp revdot Rdot : R)
    (eqn : revdot= -udotp) :
    2*udotp+2*revdot+Rdot=Rdot := by grind

/-- Differentiate H·R=1: the scalar diagonal restriction retains
the sign and both factors of R in R' = −R H' R. -/
theorem inverse_form_derivative (H Rv Hp Rp : R)
    (unit : H*Rv=1) (der : Hp*Rv+H*Rp=0) :
    Rp= -(Rv*Hp*Rv) := by grind

/-- K'=P−U+X, with X=<u,R'p>. The normalized derivative splits
into a positive unit, −2U/J, the mixed derivative, and K/J times
the logarithmic decay g=−J'/J. No derivative of the normalized
solution is thrown away. -/
theorem normalized_virial (K Kp J Jp U P X g : R)
    (sum : J=U+P) (vir : Kp=P-U+X) (logder : J*g= -Jp) :
    Kp*J-K*Jp=J*(J-2*U)+X*J+K*J*g := by grind

/-- Cutoff integration-by-parts identity controlling P on a compact
scalar interval. dB is the derivative of z²K, X the inverse-form
derivative and U,P the two positive energy components. -/
theorem compact_cutoff (z zp K Kp dB U P X : R)
    (rule : dB=2*z*zp*K+z^2*Kp) (eqn : Kp=P-U+X) :
    z^2*P=z^2*U+dB-2*z*zp*K-z^2*X := by grind

/-- Exact square underlying the absorption of each of the two cutoff
errors; it works equally for graph-dual scalar derivatives. -/
theorem young_absorption (a b : R) : a^2+4*b^2-4*a*b=(a-2*b)^2 := by grind
end Algebra

/-- If every dyadic backward growth ratio exceeded 8, the inverse
energy would grow as 8^k; quadratic growth in |φ| is only 4^k. -/
theorem dyadic_growth (x : Nat → Rat)
    (growth : ∀ k, 8*x k ≤ x (k+1)) (k : Nat) :
    (8:Rat)^k*x 0 ≤ x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := growth k
    rw [Lean.Grind.Semiring.pow_succ]
    grind

end LQG.Phenomenology.ExponentialWeakZeroNoAtom

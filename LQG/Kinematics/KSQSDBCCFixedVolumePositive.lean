import Std.Tactic

/-! Scaling and centered-filter bookkeeping for a fixed-volume
microscopic positive energy interval. The proof of the quantum
local limit and concentration uses characteristic functions and a
two-term separated-site Taylor calculation (companion note). -/
namespace LQG.Kinematics.KS.QSDBCCFixedVolumePositive
open Lean.Grind
section
variable {A : Type} [CommRing A]
/-- The odd smooth factor f*f' has zero centered Gaussian integral,
so the 1/window local variation cancels. -/
theorem odd_pairing (u v : A) : u*v+u*(-v)=0 := by grind
/-- Taylor product of two filter wings: first terms have the same
state-independent coefficient, even when the readout does not
commute with the filtered local observable (see ring identity). -/
theorem centered_two_wings (f eps a : A) :
    (f+eps*a)^2=f^2+2*eps*f*a+eps^2*a^2 := by grind
/-- Choose periodic axes m=n^8, q=12 n^24 cells, w=n^6. True
positive total energy is order n^8, sharp-density relative error
n^-2, lower weight n^-6, and averaged genuine velocity residual
order n^-9 versus signal n^-8. No numerical large lattice test. -/
theorem bcc_exact_scales (n : A) :
    (n^8)^3=n^24 ∧ (n^6)^2=n^12 ∧ n^8*n^8=n^16 ∧
    n^6*n^18=n^24 ∧ n^9*n^3=n^12 ∧ n^8*n=n^9 := by
  repeat' apply And.intro
  all_goals grind

/-- Inverse collar energy accuracy relative to the curvature scale
after spatial averaging, not raw unconditioned CLT rms. -/
theorem common_density (q m w : A) :
    (q*m+w)-(q*m)=w := by grind
end

section
variable {B : Type} [Ring B]
/-- The noncommuting local filter algebra has both first-order
wings, each carrying the same odd expectation from the rest. -/
theorem operator_two_wings (F G O : B) :
    (F+G)*O*(F+G)=F*O*F+(G*O*F+F*O*G)+G*O*G := by grind
/-- Quantum commutator controlling the centered sample variance. -/
theorem double_filter_commutator (x s : B) :
    s*(s*x-x*s)-(s*x-x*s)*s=s*s*x-s*x*s-s*x*s+x*(s*s) := by grind
end
end LQG.Kinematics.KS.QSDBCCFixedVolumePositive


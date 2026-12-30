import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.GowdySchemeAAdaptiveMourre

/-! Exact weighted current algebra of an occupation-adaptive
conjugate operator for the original all-mode K_s. The companion
proves the unbounded commutator regularity and strict Mourre
estimate modulo compact; no finite-compression spectral claim. -/
section Ring
variable {R : Type} [CommRing R]

/-- Neighboring difference factors in the actual second
commutator; all coefficients here commute as functions of H0. -/
theorem shift_commutator_difference (c cn d dn : R) :
    c*dn-d*cn=c*(dn-d)+d*(c-cn) := by grind

/-- The exact original 2/3 matter subtraction leaves 1/3
of the second-current positive coefficient. -/
theorem actual_virial_fraction (a third : R) (h : 3*third=1) :
    a^2-2*third*a^2=third*a^2 := by grind

end Ring

section Rat
/-- Finite-volume two-current lower bound after controlled loss. -/
theorem positive_weighted_currents (a g loss j y : Rat)
    (ha : 0<a) (hg : 0<g)
    (hj : 0≤j) (hy : 0≤y)
    (hjy : j+y≥4*a^2)
    (hl : loss≤(2/3)*g*a^2) :
    g*j+(g/3)*y-loss≥(2/3)*g*a^2 := by
  have hs : 0≤g*(j+y-4*a^2) :=
    Rat.mul_nonneg (by grind) (by grind)
  have ht : 0≤g*j := Rat.mul_nonneg (by grind) hj
  grind

end Rat

#print axioms shift_commutator_difference
#print axioms actual_virial_fraction
#print axioms positive_weighted_currents
end LQG.Phenomenology.GowdySchemeAAdaptiveMourre

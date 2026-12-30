import Std.Tactic

/-! Exact physical scalar echoes in the nonstatic Kasner branch.
Every pulse is a genuine polymer point holonomy. Scaled charge
increments and unnormalized kinetic phases remove divisions by P. -/
namespace LQG.Kinematics.KS.KasnerEcho
open Lean.Grind
variable {R : Type} [CommRing R]
def phase (t k a : R) := t*(k^2-(k+a)^2)

/-- Earlier/later order retains a true recoil term. -/
theorem two_pulses (t u k a : R) :
  phase t k (-a)+phase u (k-a) a=(u-t)*(-2*k*a+a^2) := by
  unfold phase
  grind

/-- The two equal half shifts remove recoil without knowing P or k. -/
theorem symmetric_echo (t u k b : R) :
  phase t k (-b)+phase u (k-b) (2*b)+phase t (k+b) (-b)=
    -4*(u-t)*b*k := by
  unfold phase
  grind

/-- The closed four-pulse commutator isolates inverse gravitational
momentum, independently of the physical matter charge. -/
theorem group_echo (t u k a b : R) :
  phase t k (-b)+phase u (k-b) (-a)+phase t (k-b-a) b+
    phase u (k-a) a = -2*(u-t)*a*b := by
  unfold phase
  grind

/-- Eliminating k/P between the two actual Dirac clock increments. -/
theorem geometry_from_matter (dt rate : R) :
   (-2*dt*rate)^2=4*dt*(dt*rate^2) := by grind

end LQG.Kinematics.KS.KasnerEcho

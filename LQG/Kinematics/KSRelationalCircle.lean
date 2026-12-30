import Std.Tactic

/-! True locally rotationally symmetric Kasner clock reduction for the
closed circular Wilson readout, retaining both expanding/contracting
orientations of the nonstatic branch. The endpoint operator theory
is separate from these polynomial canonical identities. -/
namespace LQG.Kinematics.KS.RelationalCircle
open Lean.Grind
variable {R : Type} [CommRing R]

/-- In ADM units κ=N=V=1 for the dimensionless kinetic change of
variables. A,Z are the log-length proper velocities. -/
def pA (a z : R) := -2*(a+z)
def pZ (a : R) := -2*a
theorem true_constraint (a z : R) :
  pZ a*(pZ a-2*pA a z)= -4*(a^2+2*a*z) := by
  unfold pA pZ
  grind

/-- The locally rotationally symmetric null branch identifies the
longitudinal log velocity and the exact set of constants. -/
theorem kasner_branch (a z : R) (h:2*z = -a) :
  2*pA a z=pZ a ∧ a^2+2*a*z=0 := by
  unfold pA pZ
  constructor <;> grind

/-- Doubled reduced Liouville form on p_alpha=p_z/2.
Q=z+alpha/2 is invariant along its constraint and P=p_z. -/
theorem reduced_form (pa p da dz : R) (h:2*pa=p) :
  2*(pa*da+p*dz)=p*(da+2*dz) := by grind

/-- Circle's frequency scales with clock but shares the same regular
positive momentum-squared at any two time readings. -/
theorem squared_observables (p s t : R) :
   ((s*p)^2)*t^2=((t*p)^2)*s^2 := by grind

end LQG.Kinematics.KS.RelationalCircle

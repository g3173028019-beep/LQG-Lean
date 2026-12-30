import Std.Tactic

/-! Nodal trace of the half-density commutator for real polarized
Lorentzian gravity, and link cancellation for its continuum habitat. -/
namespace LQG.Kinematics.KS.PolarizedMeasure
open Lean.Grind
variable {R : Type} [CommRing R]

/-- V times the three logarithmic label velocities: A is the on-site
lapse-gradient term, I and J the two centered gravitational potentials. -/
def logVelocity (a i j : R) : R × R × R := (-a,a-i-j,a-i+j)

/-- Twice the logarithmic diagonal derivatives of those three V-scaled
velocities. C is the actual two-neighbour lapse/curvature variation. -/
def logDiag (a c : R) : R × R × R := (-3*a,-a+c,-a+c)

theorem unweighted_trace (a i j c : R) :
  let b:=logVelocity a i j
  let d:=logDiag a c
  (b.1+d.1)+(b.2.1+d.2.1)+(b.2.2+d.2.2)=2*(c-2*a-i) := by
  dsimp [logVelocity,logDiag]
  grind

/-- The density 1/(p₁² V) adds weights -5/2,-1/2,-1/2. All terms
in the two nonlocal gravitational currents cancel, not just their
Taylor limits. -/
theorem weighted_trace (a i j c : R) :
  let b:=logVelocity a i j
  2*(c-2*a-i)-5*b.1-b.2.1-b.2.2=2*c-a := by
  dsimp [logVelocity]
  grind

/-- The directed nearest-neighbour pair, over a general commutative
ring after clearing the two cell volumes. -/
theorem actual_neighbor (nl ml nr mr fl fr vl vr pl pr : R)
    (hl:fl*vl=pl^2) (hr:fr*vr=pr^2) :
   (nl*mr-ml*nr)*fr*vr+(nr*ml-mr*nl)*fl*vl =
   (nl*mr-ml*nr)*(pr^2-pl^2) := by grind

/-- Rewriting logarithmic-area and additive electric-field variables in
the classification of the ultralocal weights (half multiples cleared).
A density of weight one leaves the projected spatial divergence unchanged. -/
theorem spatial_density (s ds q dq dr dz val fz fr : R) :
   -(s*dq+ds*q)*val+q*(fz*(-s*dz)+fr*(-s*dr))=
   -(ds*(q*val)+s*(dq*val+q*(fz*dz+fr*dr))) := by grind

theorem vacuum_coefficient : (81:Int)*125*1280=81*(625*4*64) := by decide

end LQG.Kinematics.KS.PolarizedMeasure

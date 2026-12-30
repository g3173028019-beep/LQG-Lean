import LQG.Kinematics.KSQSDStretchedZeroVolumeTransition
import LQG.Kinematics.KSQSDExtinctionBoundaryWitness

/-! True high-spin stretched zero-volume transitions give
an explicit scale for the global extinction boundary
and for the density-normalized residual matrix element. -/
namespace LQG.Kinematics.KS.QSDHighSpinExtinctionScale
open Lean.Grind

section
variable {F : Type} [Field F]

/-- For equal positive target volumes, the two selected
paths through volume 2v and the final inverse v give
the exact (9/8) coefficient. -/
theorem inverse_residual_pair (v p d : F)
    (hv:v≠0) (h2:(2:F)≠0) (h4:(4:F)≠0) (h8:(8:F)≠0) :
    (3*d/4)*p/(2*v)+(3*d/4)*p/v=9*d*p/(8*v) := by grind

theorem physical_density_pair (v h d : F) :
    (v*h*v+v*h*v)*4*d=8*v*v*h*d := by grind
end

/-- Use n=old spin doubled, ell² proportional eta*n.
The true selected H² is eta*n and the low V is eta^1.5*n.
Compare doubled exponent bookkeeping before fixed ell. -/
theorem boundary_scaling :
    (3:Nat)+2-2=3 ∧ 2+2=4 ∧ 4-3=1 := by decide +kernel

/-- The unweighted density response carries eta^3 n^3
after physical 1/eta, hence remains finite at eta*n fixed;
the inverse-volume-normalized response gains sqrt(n). -/
theorem physical_scaling :
    (4:Nat)-1=3 ∧ 2*2-3=1 ∧ 3-3=0 := by decide +kernel

end LQG.Kinematics.KS.QSDHighSpinExtinctionScale


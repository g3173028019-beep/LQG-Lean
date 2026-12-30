import Std.Tactic

/-! Actual Bianchi-I Einstein Hamiltonian and averaged null condition:
a finite-width normal Fock transport of an anisotropic pair of static
KS labels is not an ordinary positive-energy gravitational time history. -/
namespace LQG.Kinematics.KS.FockShiftTime
open Lean.Grind
variable {R : Type} [CommRing R]

/-- H = mean expansion, x,y,z = individual directional rates.
The spatially flat Hamiltonian is kappa rho + Lambda = sum_{i<j}H_i H_j. -/
theorem constraint_shear (H x y z : R) (h:x+y+z=3*H) :
    2*(x*y+y*z+z*x)=6*H^2-((x-H)^2+(y-H)^2+(z-H)^2) := by
  have hx:=congrArg (fun t : R => t*t) h
  change (x+y+z)*(x+y+z)=(3*H)*(3*H) at hx
  grind
/-- In diagonal Bianchi I, κ(ρ+p_i)=R_00+R_ii in an orthonormal frame.
Write rhs for the sum over three null directions using actual Ricci
components: R_00=-sum (dot H_i+H_i²), R_ii=dot H_i+H_i sum H_j. -/
theorem null_sum (H x y z dx dy dz : R) (h:x+y+z=3*H) :
    3*(-(dx+dy+dz)-(x^2+y^2+z^2))+(dx+dy+dz)+(x+y+z)^2
     = -2*(dx+dy+dz)-3*((x-H)^2+(y-H)^2+(z-H)^2) := by
  have hx:=congrArg (fun t : R => t*t) h
  change (x+y+z)*(x+y+z)=(3*H)*(3*H) at hx
  grind
/-- For the selected two flat vacuum endpoints, multiplying the
trace-free log shape displacements by three gives (l,l,-2l). -/
theorem endpoint_log_cost (l : R) :
    l^2+l^2+(-2*l)^2=6*l^2 := by grind
end LQG.Kinematics.KS.FockShiftTime

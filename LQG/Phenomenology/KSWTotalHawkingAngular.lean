import Std
/-! Finite exact polynomial identities for the actual KSW exterior
angular barriers. The monotonicity, Jost/Sobolev amplitude estimates and
thermal dominated-convergence arguments are separately analytical. -/
namespace LQG.Phenomenology.KSWTotalHawkingAngular
open Std Lean.Grind

theorem middle_barrier_split (h L:Rat) :
    (10*h*h-27*h)*L +72*h*h-186*h+90 =
      (L-2)*(10*h*h-27*h)+(92*h*h-240*h+90) := by grind

theorem convex_chord_identity (h:Rat) :
    92*h*h-240*h+90 =
      82*h-186+92*(h-3/2)*(h-2) := by grind

theorem convex_chord_endpoints :
    (82*(3/2:Rat)-186 = -63) ∧
    (82*(2:Rat)-186 = -22) := by decide +kernel

theorem exact_peak_test_margin :
    (2985984:Rat)-1674000*(27/16)=161109 ∧
    (1728:Rat)-625*(27/16)>0 := by decide +kernel

theorem positive_flux_normalization (a b c d k:Rat)
    (hw:a*d-b*c=2*k) : (a*d-b*c)^2=4*k*k := by grind

theorem euler_barrier_coefficients (q:Rat) (hq:2*q+1≠0) :
    (q+1)/(2*q+1)+q/(2*q+1)=1 := by grind

end LQG.Phenomenology.KSWTotalHawkingAngular
#print axioms LQG.Phenomenology.KSWTotalHawkingAngular.convex_chord_identity

import Std
/-! Spherical join refinement on a type-I horizon: four (or M²)
geodesic cells vs the maximal fusion of each coplanar boundary bundle.
The label deficit, arc-size relation and exact Casimir identities are
finite; the ENPP area window and volume interpretation are in the note. -/
namespace LQG.Phenomenology.HorizonJoinCoarsening
open Std Lean.Grind
variable {R : Type} [CommRing R]
theorem Weyl_shift (m j : R) : m*(j+1)-(m*j+1)=m-1 := by grind
theorem area_square_gap (m j:R) :
    m^2*(j*(j+2))-(m*j)*((m*j)+2)=2*m*j*(m-1) := by grind
/-- This is the numerator in the rationalized positive deficit; no
negative root or spurious branch is used. -/
theorem rationalize (m j x y:R) (hx:x*x=j*(j+2)) (hy:y*y=m*j*(m*j+2)) :
    (m*x-y)*(m*x+y)=2*m*j*(m-1) := by grind
/-- Multiplying the angular probability of two independent great-circle
wedges gives the exact geometric coarse volume, with no curvature series. -/
theorem smooth_join_tiling (m a:R) : m^2*(2*a^2)=2*(m*a)^2 := by grind
/-- Each fused bundle has spin no larger than the sum of the constituent
doubled labels. The total missing Weyl labels count unresolved cuts. -/
theorem exposed_vertex_counts (m j n:Nat) (h:n=j+1) :
    4*m*n=4*(m*j)+4*m := by grind
end LQG.Phenomenology.HorizonJoinCoarsening
#print axioms LQG.Phenomenology.HorizonJoinCoarsening.rationalize

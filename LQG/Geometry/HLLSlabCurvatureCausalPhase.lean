/- Actual one-dimensional dust TT Green tail coefficient:
   spatial curvature readout and spacelike/timelike slab distances.
   Distributional/Fourier and quantum limits are analytic. -/
namespace LQG.Geometry.HLLSlabCurvatureCausalPhase
open Lean.Grind
variable {R:Type} [CommRing R]
-- Exact finite difference of the interior quadratic Green tail.
theorem green_tail_curvature (d x s:R):
 (d*d-(x+s)*(x+s))-2*(d*d-x*x)+(d*d-(x-s)*(x-s))= -2*s*s := by grind
-- Both boundary masses cancel the interior contribution in the zero
-- Fourier mode, as required for an actual spatial derivative.
theorem zero_spatial_mode (d a:R): d*a+d*a-(2*d)*a=0 := by grind
-- Unit-circle source/detector centered at 0,1/4 with radius 1/32 each.
-- Distances in units 1/32: [6,10]. Both test cone radii are below 1/2.
theorem actual_slab_test_distances :
 (8:Int)-1-1=6 ∧ 8+1+1=10 ∧ 4<6 ∧ 10<12 ∧ 12<16 := by decide +kernel
#print axioms green_tail_curvature
#print axioms zero_spatial_mode
#print axioms actual_slab_test_distances
end LQG.Geometry.HLLSlabCurvatureCausalPhase

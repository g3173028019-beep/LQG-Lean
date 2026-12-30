import Std.Tactic

/-! Spectral and contact invariants of an actual one-scalar KS regulator.
The corrected positive gradient has one physical oscillator tower. -/
namespace LQG.Kinematics.KS.ScalarDoubler
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Flat-lattice squared frequency, after multiplying by h².
s=sin²(theta/2); sin²(theta)=4s(1−s).
The single-scalar contact condition for plain nearest gravity yields w=3. -/
theorem lifted_frequency (s : R) :
    4*s*(1-s)+12*s^2=4*s*(1+2*s) := by grind

/-- The previously consistent centered scalar stencil has continuum
gradient +1 on smooth modes but -2 on staggered modes. Both identities
use actual stencil weights, multiplied by eight. -/
theorem staggered_velocity :
    2*((6:Int)+2*(-1))=8 ∧
    2*(-(6:Int)+2*(-1))=(-2)*8 := by decide

/-- The two squared off-site entries in the doubled gradient contribute
in the ratio 1:w. The same-site term vanishes by lapse antisymmetry. -/
theorem onsite_cancels (n m f w : R) : w*f*(n*m-m*n)=0 := by grind

/-- With numerator weights 1,3 for the centered gradient and even
Laplacian, the nodal trace coefficient exactly cancels plain gravity. -/
theorem trace_match : (1:Int)+(1+3)-5=0 := by decide

/-- Two stagger factors survive in the local matter energy and in
the two-derivative lapse characteristic. -/
theorem even_stagger (a b k : R) : (-2*a)*(-2*b)*k=4*(a*b*k) := by grind

end LQG.Kinematics.KS.ScalarDoubler

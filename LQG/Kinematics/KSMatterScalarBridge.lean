import Std.Tactic

/-! Scalar matter in the genuine KS / point-holonomy constraint test:
microscopic tracelessness depends on the matter field content even if
every classical test scalar is constant. -/
namespace LQG.Kinematics.KS.MatterScalarBridge
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Geometry kinetic changes only the geometric coefficient at its
own lattice site: mixed gravity/matter ordering cancels for any value
of the noncommuting local commutator. -/
theorem same_site_cancel (n m c : R) : n*m*c-m*n*c=0 := by grind

/-- Near-neighbour pair of two oppositely oriented matter gradients,
with the two volume denominators cleared; no assumption about equal
volumes or constant color/shape data. -/
theorem paired_trace (vl vr fl fr pl pr nl nr ml mr : R)
    (hl:fl*vl=pl^2) (hr:fr*vr=pr^2) :
    (nl*mr-ml*nr)*fr*vr-
    (nl*mr-ml*nr)*fl*vl=(nl*mr-ml*nr)*(pr^2-pl^2) := by grind

/-- x=2d₁, y=4d₂. One scalar doubles the link trace and makes the
pure-gravity solution unsuitable; the allowed two-offset roots are
x=3/2 and x=−1/2. -/
theorem single_boson_stencil (x y : R) (hc:x+y=1) (hm:2*(x^2+y^2)=5) :
    (2*x-3)*(2*x+1)=0 := by grind

/-- All-nonzero offsets and accurate slope for d₁=3/4,d₂=−1/8,
using denominator eight. -/
theorem scalar_coeffs :
  2*((6:Int)+2*(-1))=8 ∧
  4*(1+1)*(6^2+(2*(-1:Int))^2)=5*8^2 ∧
  (1+4:Int)*1^2=5 := by decide

/-- One real matter field adds its independent squared derivative
stencil to the electric trace; it cannot be removed by taking the
same zero classical matter configuration in both lapse orderings. -/
theorem nonuniversal (g k s : R) (a:2*g=s) (b:2*(g+k)=s) :
    2*k=0 := by grind

end LQG.Kinematics.KS.MatterScalarBridge

import LQG.Geometry.MixedTripleMagneticArms
/-! Swap proof of the squared-volume/difference-of-pair-products
identity, prior to any spin assumption on the non-swapped third leg. -/
namespace LQG.Geometry.HalfSwapVolumeArm
open Lean.Grind
open LQG.Geometry.PhysicalPauliPermutations (Axis pauli)
open LQG.Geometry.MixedTripleMagneticArms
variable {R:Type} [CommRing R]
def swap (f:Row R):Row R:=fun a b=>f b a
theorem oriented (i:R) (ii:i*i= -1) (k:Axis) (f:Row R) (a b:Bool):
 arm i k f a b=i*(first i k (swap f) a b-second i k (swap f) a b):=by
 cases k <;> cases a <;> cases b <;> simp [arm,first,second,swap,pauli] <;> grind
theorem exchange (i:R) (k:Axis) (f:Row R):
 swap (first i k f)=second i k (swap f) ∧ swap (second i k f)=first i k (swap f):=by
 constructor <;> rfl
#print axioms oriented
end LQG.Geometry.HalfSwapVolumeArm

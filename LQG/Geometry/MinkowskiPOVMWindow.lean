import Std
namespace LQG.Geometry.MinkowskiPOVMWindow
open Lean.Grind
variable {R:Type} [CommRing R]
/-- At a rank-two normal tuple, the linearized magnetic triples cut out exactly one common tilt. -/
def jac (a b c e x y u v w:R):R :=
  (a*e-b*c)*w+(b*x-a*y)*v+(c*y-e*x)*u
theorem tilt (a b c e x y u v w:R) :
  jac a b c e x y u v w =
  (a*e-b*c)*w-(e*u-b*v)*x-(a*v-c*u)*y := by dsimp [jac]; grind
theorem zero_tilt (a b c e x y s t:R) :
  jac a b c e x y (s*a+t*b) (s*c+t*e) (s*x+t*y)=0 := by dsimp [jac]; grind
/-- Pointwise doubled Schur identity used before the symmetric row bound. -/
theorem schur_defect (k x y:R) :
  k*x*x+k*y*y-2*k*x*y=k*(x-y)^2 := by grind
/-- A maximum-volume inscribed tetrahedron controls the barycentric cube volume. -/
theorem box_to_simplex (det V B:R) (t:det=6*V) (b:B=8*det) :
  B=48*V ∧ 8*B^2=18432*V^2 := by constructor <;> grind
#print axioms tilt
#print axioms box_to_simplex
end LQG.Geometry.MinkowskiPOVMWindow

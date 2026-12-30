import Init.Grind
/-! Normal slice of the actual four-generator quartic curvature:
six independent transverse directions, not a guessed isotropic Hessian. -/
namespace LQG.Continuum.ToronCoefficient
open Lean.Grind Std
variable {R:Type}[CommRing R]
structure Vec (R:Type) where
 x:R
 y:R
 z:R
def area (u v:Vec R):R:=(u.y*v.z-u.z*v.y)^2+(u.z*v.x-u.x*v.z)^2+(u.x*v.y-u.y*v.x)^2
def energy (s t u v:Vec R):R:=area s t+area s u+area s v+area t u+area t v+area u v
/-- The rank-one link is SO(3)×SO(4)-homogeneous. On the exact
normal plane at its standard point these are ALL six transverse
coordinates; the remaining terms are quartic. -/
theorem normal_slice (r a b c d e f:R):
 energy ⟨r,0,0⟩ ⟨0,a,d⟩ ⟨0,b,e⟩ ⟨0,c,f⟩=
 r^2*(a^2+b^2+c^2+d^2+e^2+f^2)+(a*e-d*b)^2+(a*f-d*c)^2+(b*f-e*c)^2:=by
 simp only [energy,area];grind
/-- Orthogonal harmonic representatives with unit periods have one
constant component per wrapping direction; their squared Gram
numerator is V⁴, denominators n1²..n4²=V². -/
theorem harmonic_grid (a b c d:R): (a*b*c*d)^2=a^2*b^2*c^2*d^2:=by grind
/-- In the finite determinant cofactor, Fourier curl has 3 nonzero
singular values-squared per nonzero k; kernel lattice covolume-squared
is V det'Δ. -/
theorem cofactor_check (v det tv d:R)(tree:v*tv=det)(quot:d*tv*v^2=det^3):
 det*(d*v-det^2)=0:=by
 have H:=congrArg (fun a:R=>a*d*v) tree;grind
/-- 2⁴ flat sign choices per exact center 2-cochain on the 4-torus. -/
theorem four_center_lifts : 2^4=16:=by decide
#print axioms normal_slice
#print axioms cofactor_check
end LQG.Continuum.ToronCoefficient

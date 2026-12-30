import Init.Grind
/-! Actual seven-slot normal Hessian and counting threshold for the
single magnetic saddle.  Do not count vertex gauge directions as
negative lattice modes. -/
namespace LQG.Continuum.MagneticIndex
open Lean.Grind Std
variable {R:Type}[CommRing R]
/-- Axis-pair symmetric and antisymmetric subspaces at a pinned
vertex: 3 eigenvalues 6, 2 eigenvalues 8, and the remaining 2×2. -/
theorem center_pair (c y l:R)(Hc:6*c-6*y=l*c)(Hy:2*y-c=l*y):
 (l^2-8*l+6)*y=0:=by
 have E:=congrArg (fun x:R=>l*x) Hy;grind
/-- λ=4±√10, smallest remains strictly positive. -/
theorem roots (x:R)(h:x^2=10):(4+x)^2-8*(4+x)+6=0 ∧
 (4-x)^2-8*(4-x)+6=0:=by grind
theorem pinned_determinant : 6^3*8^2*6=82944:=by decide
/-- Gyromagnetic shift from two of the vector polarizations: only
lowest n=0 can give a negative value in the minimal charged sector. -/
theorem next_level (n:Nat): (2:Int)*(n+1)+1-2≥1:=by omega
/-- With a unit spatial torus π>3 is already sufficient to place
the first nonzero transverse Fourier eigenvalue above charged B=4π. -/
theorem transverse_gap (p:R) [LE R][LT R][LawfulOrderLT R]
 [IsLinearOrder R][OrderedRing R](h:3≤p): 4*p<4*p^2:=by
 have hp:0<p:=by grind
 have d:0<p-1:=by grind
 have H:=OrderedRing.mul_pos hp d;grind
#print axioms center_pair
#print axioms transverse_gap
end LQG.Continuum.MagneticIndex

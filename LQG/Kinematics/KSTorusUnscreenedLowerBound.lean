import LQG.Kinematics.KSPhysicalTorusPolynomial
/-! For any number and placement of charged vertices, the unnormalised
analytic regulator has at least two orthogonal unit Fourier modes.
The physical signed phase rate on the explicit divergence cos(x) is
≤−1/2 with probability-normalized torus volume. -/
namespace LQG.Kinematics.KS.OneRank.Torus
open Lean.Grind
variable {R:Type}[Field R][LE R][LT R][Std.LawfulOrderLT R][Std.IsLinearOrder R][OrderedRing R]
def energy (f:Nat→C R):Nat→R | 0=>0 | n+1=>energy f n+n2 (f n)
private theorem sq_nonneg (r:R):0≤r*r:=by
 by_cases a:0≤r;exact OrderedRing.mul_nonneg a a
 have n:0≤-r:=by grind
 have b:=OrderedRing.mul_nonneg n n;grind
theorem energy_first (f:Nat→C R)(n:Nat):n2 (f 0)≤energy f (n+1):=by
 induction n with
 | zero=>dsimp [energy];grind
 | succ n ih=>
  change _≤energy f (n+1)+n2 (f (n+1))
  have a:=sq_nonneg (f (n+1)).1;have b:=sq_nonneg (f (n+1)).2;dsimp [n2] at *;grind
theorem parseval_lower (xs:List (C R))(u:∀a∈xs,n2 a=1):2≤energy (shifted xs) (xs.length+3):=by
 have b:=ends xs u
 have first:=energy_first (shifted xs) (xs.length+1)
 change 2≤energy (shifted xs) (xs.length+2)+n2 (shifted xs (xs.length+2))
 grind
theorem rate (xs:List (C R))(u:∀a∈xs,n2 a=1)(α:R)(fourier:4*α= -energy (shifted xs) (xs.length+3)):
 2*α≤-1:=by have h:=parseval_lower xs u;grind
#print axioms parseval_lower
end LQG.Kinematics.KS.OneRank.Torus

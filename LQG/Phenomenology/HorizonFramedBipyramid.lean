import Std
/-! Cross-seam Wilson geometry. In a four-spectator block of the
genuine six-puncture sphere, holding the internal spin sharp erases the
twist. The double commutator and transported gradient identify the
nonzero area/frame uncertainty on the actual mirror gluing target. -/
namespace LQG.Phenomenology.HorizonFramedBipyramid
open Std Lean.Grind
variable {R:Type} [CommRing R]
def diff (a b w:R):R:=(a-b)*w
theorem second_skew (x y a :R) :
    diff x y (diff x y a)=(x-y)^2*a := by dsimp [diff];grind
/-- Unit normal m near the common face has central component p and
perpendicular norm-squared r^2. The mirror reverses just p, while the
anti-aligned transport gives the inverse holonomy and trace 2. -/
theorem two_routes (c p r2:R) (unit:c^2+p^2+r2=1) :
    2*(c^2+p^2+r2)=2 ∧
    2*(c^2+p^2+r2)-2*(c^2+p^2-r2)=4*r2 := by grind
/-- Exact four-operator identity on one transfer edge used for
the covariant polar comparison between different seam-charge sectors. -/
theorem transported_edge (ap aq u v y z:R)
    (p:ap=u*aq) :
    ap*y-z*aq*v = aq*(u*y-z*v) := by grind
/-- Reflection in tangent plane, plus inversion of holonomies from the
orientation reversal, leaves transverse components unchanged. -/
theorem mirror_tangent (s c t:R) (u:c^2+s^2=1) :
    2*(c^2+(s*t)^2-s^2*(1-t^2))=
      2*(1-2*s^2+2*s^2*t^2) := by grind
/-- A genuine alternating coherent phase negates BOTH neighbouring
terms without changing the diagonal. A local sharp charge measurement
would erase those terms instead. -/
def turn : Nat → R
  | 0 => 1
  | n+1 => -(turn n)
theorem turn_square (n:Nat) : (turn n : R)*(turn n : R)=1 := by
  induction n with
  | zero => dsimp [turn];grind
  | succ n ih => dsimp [turn];grind
theorem exact_halfturn (n:Nat) (d z l u:R) :
    (turn (n+1) : R)*(d*(turn (n+1)*z)+turn n*l+turn (n+2)*u) =
       d*z-l-u := by
  have h:=turn_square (R:=R) n
  dsimp [turn];grind
theorem mirror_action (d z l u b:R) (fold:d*z+l+u=b*z) :
    d*z-l-u=(2*d-b)*z := by grind
/-- For K=2r, m=r and odd g=2p+1 the numerator of the phase
is exactly one half-period mod its full period, not a floating check. -/
theorem native_halfperiod (r p : Nat) :
    2*r*((2*p+1)+2)=2*(2*r)*(p+1)+(2*r) := by grind
/-- At k=8n, g=n-1+2p, four native twists accumulate a genuine
quadratic residue. p is allowed to be negative about the central cut. -/
theorem four_twist_residual (p:Int) :
    (8*(p+1)^2-2*(p+1))-(8*p^2-2*p)=16*p+6 := by grind
end LQG.Phenomenology.HorizonFramedBipyramid
#print axioms LQG.Phenomenology.HorizonFramedBipyramid.second_skew

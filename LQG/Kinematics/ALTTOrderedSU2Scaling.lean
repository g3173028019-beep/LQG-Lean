import LQG.Kinematics.ALTrueTTLoopSurface
/-! Critical scaling of a genuinely path-ordered SU(2) probe of the
equal-time free TT connection. This checks the anisotropic spin-half
and adjoint generators and the gauge-invariant rectangular moment,
without mistaking the three color components for commuting matrices. -/
namespace LQG.Kinematics.TTNonabelianHolonomy
open Lean.Grind
open LQG.Kinematics.PetalOrientation
open LQG.Kinematics.TTLoopSurface
variable {R:Type} [CommRing R]
def second (n v:V R):V R:=n.cross (n.cross v)
def add3 (a b c:V R):V R:=(a.plus b).plus c
def gen (n v:V R):V R:=(add3 (second ex v) (second ey v) (second ez v)).plus (second n v)
theorem transverse_cross (n v:V R)(unit:n.dot n=1):
  second n v=(V.scale (n.dot v) n).plus (V.neg v):=by
  cases n;cases v;dsimp [second,V.dot,V.cross,V.scale,V.plus,V.neg] at *
  congr 1 <;> grind
theorem actual_adjoint_generator (n v:V R)(unit:n.dot n=1):
  gen n v=(V.scale (n.dot v) n).plus (V.scale (-3) v):=by
  unfold gen
  rw [transverse_cross n v unit]
  cases v;cases n;dsimp [add3,second,ex,ey,ez,V.cross,V.dot,V.plus,V.scale,V.neg]
  congr 1 <;> grind
def imag (n:V R):Q R:=⟨0,n⟩
theorem spin_half_square (n:V R)(unit:n.dot n=1):
  (imag n).prod (imag n)=⟨-1,V.zero⟩:=by
  apply Q.ext <;> dsimp [imag,Q.prod,V.scale,V.plus,V.zero,V.cross,V.dot] at * <;> grind
def edge (n:V R)(par perp:R)(v:V R):V R:=
  (V.scale perp v).plus (V.scale ((par-perp)*(n.dot v)) n)
theorem adj_heat_axis (n:V R)(a b:R)(unit:n.dot n=1):edge n a b n=V.scale a n:=by
  unfold edge;rw [unit];cases n;dsimp [V.scale,V.plus];congr 1 <;> grind
theorem adj_heat_orth (n v:V R)(a b:R)(ort:n.dot v=0):edge n a b v=V.scale b v:=by
  unfold edge;rw [ort];cases v;cases n;dsimp [V.scale,V.plus];congr 1 <;> grind
def rect (a b c d:R)(v:V R):V R:=edge ey c d (edge ex a b (edge ey c d (edge ex a b v)))
def tr (F:V R→V R):R:=(F ex).x+(F ey).y+(F ez).z
theorem ordered_rect (a b c d:R):
  tr (rect a b c d)=a^2*d^2+b^2*c^2+b^2*d^2:=by
  dsimp [tr,rect,edge,ex,ey,ez,V.dot,V.plus,V.scale];grind
/-- The positive covariance contracts a color amplitude with
I+n nᵀ, not the scalar heat metric. -/
def diffusion (n u v:V R):R:=u.dot v+(n.dot u)*(n.dot v)
theorem diamond (n u v:V R):
  diffusion n (u.plus v) (u.plus v)-diffusion n (u.plus (V.neg v)) (u.plus (V.neg v))
    =4*diffusion n u v:=by dsimp [diffusion,V.dot,V.plus,V.neg];grind
#print axioms actual_adjoint_generator
#print axioms spin_half_square
#print axioms ordered_rect
end LQG.Kinematics.TTNonabelianHolonomy

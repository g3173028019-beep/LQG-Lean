import Std.Tactic

/-! Spatial shift/lapse algebra used in the genuinely local
graph-preserving semiclassical Dirac comparison. -/
namespace LQG.Kinematics.KS.GlobalSemiclassicalDHDD
open Lean.Grind
variable {R : Type} [CommRing R]

structure V (R : Type) where
  x : R
  y : R
  z : R
def dot (a b : V R) := a.x*b.x+a.y*b.y+a.z*b.z
def add (a b : V R) : V R := ⟨a.x+b.x,a.y+b.y,a.z+b.z⟩
def neg (a : V R) : V R := ⟨-a.x,-a.y,-a.z⟩
def scale (h : R) (a : V R) : V R := ⟨h*a.x,h*a.y,h*a.z⟩

/-- A symmetric scalar Hessian has no contribution to the
commutator of two directional lapse derivatives. -/
theorem symmetric_lapse_hessian (S T : V R) (a b c d e f : R) :
    dot S ⟨a*T.x+d*T.y+e*T.z,d*T.x+b*T.y+f*T.z,
      e*T.x+f*T.y+c*T.z⟩ =
    dot T ⟨a*S.x+d*S.y+e*S.z,d*S.x+b*S.y+f*S.z,
      e*S.x+f*S.y+c*S.z⟩ := by
  cases S
  cases T
  simp only [dot]
  grind only

/-- Exact vector-weight derivative split underlying
L_S L_T lapse - L_T L_S lapse. -/
theorem derivative_weight_split (S T dS dT g : V R) (h k : R) :
    h*dot dT g + dot T (scale h g)-
      (k*dot dS g+dot S (scale k g)) =
    dot (add (scale h dT) (neg (scale k dS))) g+
      h*dot T g-k*dot S g := by
  cases S
  cases T
  cases dS
  cases dT
  cases g
  simp only [dot,scale,add,neg]
  grind only

end LQG.Kinematics.KS.GlobalSemiclassicalDHDD

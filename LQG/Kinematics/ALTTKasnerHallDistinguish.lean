import LQG.Kinematics.ALTTKasnerStapleWilson

/-! The sign-sensitive coefficient in the *Gauss projected* three-loop
Hall state is an orbit-normal component. It is not the squared distance
between three arbitrarily aligned open colour frames. -/
namespace LQG.Kinematics.KasnerHallDistinguish
open Lean.Grind
open LQG.Kinematics.KasnerStapleWilson
variable {R : Type} [CommRing R]

private theorem sameV {v w : V R} (hx : v.x=w.x) (hy : v.y=w.y) (hz : v.z=w.z) : v=w := by
  cases v
  cases w
  simp_all

def sq (v : V R) := dot v v
def subV (a b : V R) := plus a (scale (-1) b)

/-- Exact SU(2) adjoint action on a quaternion vector. No information
about the scalar part of the transported plaquette is needed. -/
theorem transport_vector (x g : Q R) :
    (moved x g).v=
      plus (plus (scale (x.s^2-sq x.v) g.v) (scale (2*dot x.v g.v) x.v))
        (scale (2*x.s) (cross x.v g.v)) := by
  apply sameV <;> dsimp [moved,mul,cj,sq,dot,plus,scale,cross] <;> grind

/-- The same infinitesimal frame rotation acts on both copies of G.
Their opposite physical connector contributions cannot be optimized
away. Here r is the common residual and h=a×G. -/
theorem three_loop_residual (r h : V R) :
    sq (plus r (scale 2 h))+sq (subV r (scale 2 h))=2*sq r+8*sq h := by
  simp only [sq,subV,plus,scale,dot]
  grind

theorem normal_of_plaquette_axes (a b c : V R) :
    cross (cross a b) (cross c a)=scale (-(dot (cross a b) c)) a := by
  apply sameV <;> dsimp [cross,scale,dot] <;> grind

/-- Weighted normal distance between the two offset infinitesimal
gauge orbits. This is the exact completing-square center. -/
theorem nearest_lines (w z x p q : R) :
    (w+z)*(w*(x-p)^2+z*(x-q)^2)-w*z*(p-q)^2 =
      ((w+z)*x-w*p-z*q)^2 := by grind

theorem normalized_kasner_example :
    let a : V Int := ⟨2,0,0⟩
    let b : V Int := ⟨0,2,0⟩
    let c : V Int := ⟨0,0,-1⟩
    dot (cross a b) c= -4 ∧
       8*sq (cross a (cross c a))=128 ∧ dot a (subV b c)=0 := by decide

#print axioms transport_vector
#print axioms three_loop_residual
#print axioms normal_of_plaquette_axes
#print axioms nearest_lines
end LQG.Kinematics.KasnerHallDistinguish

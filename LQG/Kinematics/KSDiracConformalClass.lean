import Std.Tactic

/-! Local Clifford, Weyl-symbol and sphere-moment algebra for
a half-density Dirac sea under a genuine spatial conformal change. -/
namespace LQG.Kinematics.KS.DiracConformalClass
open Lean.Grind
variable {R : Type} [CommRing R]

def dot (x y : R × R × R) := x.1*y.1+x.2.1*y.2.1+x.2.2*y.2.2

/-- The derivative of the unit Clifford symbol is purely transverse:
its anticommutator with the principal Dirac symbol vanishes. -/
theorem unit_symbol_tangent (x y z a b c : R)
    (h : x*x+y*y+z*z=1) :
    let t := x*a+y*b+z*c
    x*(a-t*x)+y*(b-t*y)+z*(c-t*z)=0 := by
  dsimp
  grind

/-- Squared transverse Hessian, without any branch of a square root.
In an eigenbasis of the Hessian one integrates x=n1²,y=n2²,z=n3². -/
theorem transverse_hessian (a b c x y z : R) :
    (x+y+z)*(a^2*x+b^2*y+c^2*z)-(a*x+b*y+c*z)^2
    =(a-b)^2*x*y+(a-c)^2*x*z+(b-c)^2*y*z := by grind

theorem shear_invariant (a b c : R) :
    (a-b)^2+(a-c)^2+(b-c)^2
      =3*(a^2+b^2+c^2)-(a+b+c)^2 := by grind

/-- In a reference helicity basis the true left/right symmetrized
metric perturbation between different momenta has coefficient (s−r),
not (s+r): old incoming energy is −r, outgoing is +s. -/
theorem midpoint_energy (r s overlap left right : R)
    (hl : left=s*overlap) (hr : right= -r*overlap) :
    left+right=(s-r)*overlap := by grind

/-- This product is the exact rationalized two-mode angle numerator
times its extra conformal radial suppression. -/
theorem two_mode_angle (r s d : R) :
    (s-r)^2*(r*s-d)*(r*s+d)=(s-r)^2*(r^2*s^2-d^2) := by grind

end LQG.Kinematics.KS.DiracConformalClass

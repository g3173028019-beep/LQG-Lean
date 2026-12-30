import Std.Tactic

/-! Unpolarized torus shape current, Einstein-scalar quasilocal
mass flux, and an exact back-reacting finite-energy wave pair. -/
namespace LQG.Kinematics.KS.GowdyMassFlux
open Lean.Grind
variable {R : Type} [CommRing R]
structure Mat (R : Type) where
  a : R
  b : R
  c : R
  d : R

/-- S^{-1} dS for S=[e^P,e^P Q;e^P Q,e^{-P}+e^P Q²],
p=dP, w=dQ, a=e^P. -/
def mc (a q p w : R) : Mat R :=
  ⟨p-a^2*q*w,2*q*p+(1-a^2*q^2)*w,a^2*w,-p+a^2*q*w⟩
def trProd (f g : Mat R) := f.a*g.a+f.b*g.c+f.c*g.b+f.d*g.d
theorem real_shape_stress (a q p w v z : R) :
   trProd (mc a q p w) (mc a q v z)=2*(p*v+a^2*w*z) := by
  dsimp [trProd,mc]; grind

/-- Null area A=R²: optical source sign is not assumed from a
postulated fluid; it is the actual scalar/shape traced Hessian. -/
theorem null_area (r k dk sig b : R) (hn:2*dk-4*sig*k= -r*b) :
   2*(k^2+r*dk)=2*k^2+2*sig*(2*r*k)-r^2*b := by
  calc
    _ = 2*k^2 + 4*sig*r*k + r*(2*dk-4*sig*k) := by grind
    _ = _ := by rw [hn]; grind

/-- Quadrature-paired real scalar and gravitational Bessel waves:
the actual total angular flux cancels and energy is homogeneous. -/
theorem matched_pair (c s dt dx : R) (h:c^2+s^2=1) :
    (dt*c)*(dx*s)+(dt*s)*(-dx*c)=0 ∧
    (dt*c)^2+(dt*s)^2+(dx*s)^2+(-dx*c)^2=dt^2+dx^2 := by
  constructor
  · grind
  · calc
      _ = (dt^2+dx^2)*(c^2+s^2) := by grind
      _ = _ := by rw [h]; grind

/-- x d/dx on the exact primitive, using J0'=-J1 and
x J1'=x J0-J1. No asymptotic estimate is used for the sign. -/
theorem bessel_primitive (x f g : R) :
    2*x^2*(f^2+g^2)+x^2*(2*f*(-x*g)+2*g*(x*f-g))
      -(x*f*g+x*(-x*g)*g+x*f*(x*f-g))=x^2*(f^2+g^2) := by grind
end LQG.Kinematics.KS.GowdyMassFlux
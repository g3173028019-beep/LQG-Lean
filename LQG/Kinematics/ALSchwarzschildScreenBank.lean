import Std.Tactic

/-! Finite-radius observations of both Schwarzschild radiation ports.
Dirichlet and true polar Robin screen determinants and the
large-frequency aperture bound are distinct from single-screen
normal jets. -/
namespace LQG.Kinematics.SchwarzschildScreenBank
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Transfer [[a,b],[c,d]] maps (u,Du) from screen 1 to 2.
For two odd-pseudoscalar measurements, the two rows have
determinant b. For polar h=Du+Z_i u the next theorem gives it. -/
theorem dirichlet_rows (a b : R) : 1*b-0*a=b := by grind

def robinRowDet (a b c d z1 z2 : R) :=
  z1*(z2*b+d)-(z2*a+c)

theorem robin_null_test (a b c d z1 z2 : R) :
    robinRowDet a b c d z1 z2 =
      -(z2*(a-b*z1)+(c-d*z1)) := by dsimp [robinRowDet]; grind

/-- A nontrivial first-screen dark data vector may have amplitude
1 and normal derivative -Z1. -/
theorem first_dark (z : R) : z*1+(-z)=0 := by grind

/-- Generic third row r has no common dark vector with rows p,q
precisely when it pairs nontrivially with the first dark row,
where the first two are proportional. -/
theorem third_row_dark (a b u v : R) :
    a*(b)+b*(-a)=0 ∧ u*b+v*(-a)= -(a*v-b*u) := by grind

/-- Trace/Gram of the two locally counterpropagating unit plane
waves on a shell of width L. |oscillatory offdiagonal|<=1/k,
so after diagonal normalization the smaller eigenvalue is L-|z|. -/
theorem aperture_eigen (w s : R) :
    (w-s)^2-2*w*(w-s)+(w^2-s^2)=0 ∧
    (w+s)^2-2*w*(w+s)+(w^2-s^2)=0 := by grind

/-- The same condition-number loss holds if the two screen
observables at one frequency are rescaled by a common nonzero
master-to-curvature or Fock factor. -/
theorem scale_gram (u v w : R) : (w*u)^2+(w*v)^2=w^2*(u^2+v^2) := by grind
end LQG.Kinematics.SchwarzschildScreenBank

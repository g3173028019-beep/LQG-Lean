import Std.Tactic

/-! Certificates for the nonlinear, plane-polarized vacuum constraint.
No field equations are assumed in the local lapse-jet identity.
A separate calculation is the exact composition law of actual
background translations on any finite Fourier grid. -/
namespace LQG.Kinematics.KS.PolarizedScalar
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Euler derivative with respect to log a, with its common bc/a removed. -/
def ea (y z n dn : R) := n*y*z+dn*(y+z)
/-- Euler derivative with respect to log b; dz is the spatial derivative of z. -/
def eb (x y z dz n dn ddn : R) :=
  -(n*y*z+dn*(y+z))+(-x+y+z)*(n*z+dn)+dn*z+n*dz+ddn
/-- Euler derivative with respect to log c. -/
def ec (x y z dy n dn ddn : R) :=
  -(n*y*z+dn*(y+z))+(-x+y+z)*(n*y+dn)+dn*y+n*dy+ddn
def mix (l₁ l₂ l₃ x y z dy dz n dn ddn : R) :=
  l₁*ea y z n dn+l₂*eb x y z dz n dn ddn+l₃*ec x y z dy n dn ddn

/-- Full cancellation of both lapses' undifferentiated jets; the remaining
second derivatives combine to the derivative of the shift W. -/
theorem mixed_lapses (l₁ l₂ l₃ x y z dy dz n dn ddn m dm ddm : R) :
    m*mix l₁ l₂ l₃ x y z dy dz n dn ddn-
    n*mix l₁ l₂ l₃ x y z dy dz m dm ddm =
   -(n*dm-m*dn)*(l₁*(y+z)+l₂*(-x+z)+l₃*(-x+y))-
     (n*ddm-m*ddn)*(l₂+l₃) := by
  unfold mix ea eb ec
  grind

/-- After periodic integration by parts, the surviving coefficient is
p₂ k₂' + p₃ k₃' − k₁ p₁', not just a lapse-dependent antisymmetric form.
The inverse square metric component is restored in the analysis. -/
theorem shift_current (l₁ l₂ l₃ dl₂ dl₃ x y z : R) :
   dl₂+dl₃-2*x*(l₂+l₃)-
     (l₁*(y+z)+l₂*(-x+z)+l₃*(-x+y)) =
    (dl₂-(x+z)*l₂)+(dl₃-(x+y)*l₃)-(y+z)*l₁ := by
  grind

/-- On the doubled integer grid the two Weyl midpoint coefficients in
a genuine composed shift are evaluated at +e and -d from the common
midpoint, in any number of real Fourier components. -/
theorem midpoint_product {ι : Type} (a b : (ι → Int) → R) (u d e : ι → Int) :
   a (fun j => u j+2*e j+d j)*b (fun j => u j+e j) =
   a (fun j => (u j+d j+e j)+e j)*b (fun j => (u j+d j+e j)-d j) := by
  have h1 : (fun j => u j+2*e j+d j) =
            (fun j => (u j+d j+e j)+e j) := by funext j; omega
  have h2 : (fun j => u j+e j) =
            (fun j => (u j+d j+e j)-d j) := by funext j; omega
  rw [h1,h2]

end LQG.Kinematics.KS.PolarizedScalar

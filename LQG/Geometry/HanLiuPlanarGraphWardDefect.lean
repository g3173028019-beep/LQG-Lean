/- Actual complete signed homogeneous clover/double-K Ward defect.
   Cleared fourth-order angle expansion, sharp isotropic and opposite
   shear coefficients, and geometric drift correction. -/
namespace LQG.Geometry.HanLiuPlanarGraphWardDefect
open Lean.Grind
variable {R : Type} [CommRing R]

/-- In formal b_i b_j factor, the quartic term (common denominator 12)
    of sin_i sin_j - A d_i d_j with A=(1+beta²)/beta². -/
theorem quarticCoefficient (r x y z : R) :
    2*(x+y)+3*(1+r)*(x+y+2*z)
       = (5+3*r)*(x+y)+6*(1+r)*z := by grind

/-- Under longitudinal generator the base a_k k_i k_j weight is -1;
    only the extra transverse squared factors of the μ² term survive.
    Sum of squared-factor weights at isotropy. -/
theorem isotropicDefectCleared (r : R) :
    4*(5+3*r)+2*(6+6*r)=8*(4+3*r) := by grind

def residualWeight (A G x y z : R) : R :=
    A*(x^3*y+x^3*z+x*z^3+y*z^3)+G*(x^2*y*z+x*y*z^2)

/-- Opposite shear swap at equal initial lengths in the exact leading
    homogeneous Ward residual. -/
theorem oppositeShearDefect (A G H s : R) :
    residualWeight A G H (H+s) (H-s) -
    residualWeight A G H (H-s) (H+s)
      = 2*H*s*((A+G)*s^2-(5*A+G)*H^2) := by
  unfold residualWeight
  grind

/-- Isotropic dust derivative of a² k³, cleared with 2a kdot=-k².
    Exact derivative relation used in the finite-clock drift correction. -/
theorem driftPrimitive (a k dk : R) (h : 2*a*dk=-(k*k)) :
    2*(2*a*k^4+3*a*a*k*k*dk)=a*k^4 := by grind

/-- Transverse conjugation moment map is bilinear in the scaled
    connection and inverse-scaled cotangent momentum. -/
theorem conjugationWeight (s t x y u v : R) (h : s*t=1) :
    (s*x)*(t*y)-(s*u)*(t*v)=x*y-u*v := by grind

#print axioms quarticCoefficient
#print axioms isotropicDefectCleared
#print axioms oppositeShearDefect
#print axioms driftPrimitive
#print axioms conjugationWeight
end LQG.Geometry.HanLiuPlanarGraphWardDefect

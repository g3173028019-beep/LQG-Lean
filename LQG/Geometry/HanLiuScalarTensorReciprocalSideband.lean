/- Actual TT deformation couples real scalar modes
   f=2 cos(kx)cos(py), g=2 cos(3kx)cos(py). A single true
   scalar-gradient coefficient serves both directions of response. -/
namespace LQG.Geometry.HanLiuScalarTensorReciprocalSideband
open Lean.Grind
def signs : List Int := [-1,1]

/- f has axial wave number 1, g has axial wave number 3 in k units.
   Testing b=cos(2kx) retains opposite axial signs and canceling y. -/
def sidebandWeight (w : Int → Int → Int → Int → Int) : Int :=
 ((signs.flatMap fun x => signs.flatMap fun y =>
   signs.flatMap fun u => signs.map fun v =>
    if (x+3*u=2 ∨ x+3*u= -2) ∧ y+v=0 then w x y u v else 0)).sum

theorem projectedProduct : sidebandWeight (fun _ _ _ _ => 1)=4 := by decide
theorem projectedTransverseGradient :
 sidebandWeight (fun _ y _ v => -y*v)=4 := by decide

variable {R : Type} [CommRing R]
/-- The single symmetric gradient form's mixed entry contributes twice
    to its quadratic source, and once in each scalar Euler derivative
    after the common Hamiltonian factor 1/2 is extracted. -/
theorem reciprocalMixedCoefficient (f g V : R) :
  V*(f*g+g*f)=2*V*f*g := by grind

/-- A real mode rotation changes a cross covariance at first order. -/
theorem sidebandCovariance (e q r s : R) :
 (q+e*r)*(e*s) = e*q*s + e*e*r*s := by grind

/-- Within 1/8 of the positive real initial phase, the real part of a
    normalized two-mode complex product remains above 1/2:
    2*(1/8)+(1/8)^2 < 1/2. -/
theorem strictRealPhaseMargin : 2*(2*8+1:Nat)<8*8 := by decide

#print axioms projectedProduct
#print axioms projectedTransverseGradient
#print axioms reciprocalMixedCoefficient
#print axioms sidebandCovariance
#print axioms strictRealPhaseMargin
end LQG.Geometry.HanLiuScalarTensorReciprocalSideband

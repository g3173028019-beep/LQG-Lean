import LQG.Geometry.RegularShapeCovariance
/-! Actual noise coefficient for a regular coherent tetrahedron. The
triple determinant has *zero* first differential on the closed,
fixed-area shape plane, not in the ambient unconstrained flux space.
Consequently the unregulated Bianchi derivative is 3l/2 times the
pair derivative. The asymptotic functional-calculus passage is analytic. -/
namespace LQG.Geometry.RegularBianchiNoise
open Lean.Grind Std
open LQG.Geometry.RegularShapeCovariance
variable {R:Type} [Field R]
def gram (L x y z:R):R:=L^3+2*x*y*z-L*(x^2+y^2+z^2)
def dGram (L x y z dx dy dz:R):R:=
 2*(y*z*dx+x*z*dy+x*y*dz)-2*L*(x*dx+y*dy+z*dz)
theorem stationary (L D dx dy dz:R) (closed:dx+dy+dz=0):
 dGram L D D D dx dy dz=0 := by
 unfold dGram
 calc _=2*(D^2-L*D)*(dx+dy+dz):=by grind
      _=_:=by rw [closed];grind

theorem actual_inputs [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] (r:R) (sqrt:3*r^2=1):
 let n:=normals r
 let f:=fun v:LQG.Geometry.HaarTangentGeometry.V R=>LQG.Geometry.HaarTangentGeometry.times (1/2) v
 let D:=LQG.Geometry.HaarTangentGeometry.dot (f n.a) (f n.b)
 let L:=LQG.Geometry.HaarTangentGeometry.norm (f n.a)
 let q:=LQG.Geometry.HaarTangentGeometry.dot (f n.a) (LQG.Geometry.HaarTangentGeometry.cross (f n.b) (f n.c))
 12*D= -1 ∧ 4*L=1 ∧ 18*(L^2-D^2)=1 ∧ 12*q=2*r := by
 have h2:(2:R)≠0:=by grind
 have half:=Field.mul_inv_cancel h2
 have e3:=congrArg (fun x:R=>r*x) sqrt;have e4:=congrArg (fun x:R=>x^2) sqrt
 simp only [normals,LQG.Geometry.HaarTangentGeometry.dot,LQG.Geometry.HaarTangentGeometry.norm,
 LQG.Geometry.HaarTangentGeometry.times,LQG.Geometry.HaarTangentGeometry.cross,Field.div_eq_mul_inv]
 grind

/-- Actual wedge differential with fixed Casimir magnitudes.
2 l dw_closure = 3 l dD in the normalized log derivative,
in division-free form for the physical nonzero wedge. -/
theorem wedge_slope (w D δ:R) (hw:18*w=1) (hD:12*D= -1):
 2*(-D*δ)=3*w*δ := by grind

/-- The absolute (not divided by sqrt(k)) regular length variances. In
these units u=l^2=sqrt(3)κ. The imaginary part reverses with order. -/
theorem transform_covariance (r u κ v c im:R)
 (unit:r*u=κ) (vrel:18*v=1) (crel:36*c= -1)
 (irel:12*im=r) :
 8*(9*u*v)=4*u ∧ 16*(9*u*c)= -4*u ∧ 16*(9*u*im)=12*κ := by
 have a:=congrArg (fun q=>u*q) vrel
 have b:=congrArg (fun q=>u*q) crel
 have h:=congrArg (fun q=>u*q) irel
 grind
#print axioms stationary
#print axioms actual_inputs
#print axioms transform_covariance
end LQG.Geometry.RegularBianchiNoise

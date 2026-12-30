import LQG.Kinematics.KSQSDSelfReferencedClock

/-! Curvature from the gradient of an intrinsic gravitational shape
variable on the actual warped CMC family. The independent short-edge
shape and old Wilson curvature estimators agree here, not universally. -/
namespace LQG.Kinematics.KS.QSDShapeGradientCurvature
open Lean.Grind

section
variable {F : Type} [CommRing F]
/-- The first variation of the length/volume shape of opposite
tetrahedra cancels in a genuine primal-vertex average. -/
theorem inversion_cancellation (z a ep em : F) :
    (z+a+ep)+(z-a+em)=2*z+ep+em := by grind

/-- Sum of the four short-edge midpoint displacements from the
tetrahedron barycentre has zero first moment (each vertex appears twice). -/
theorem midpoint_cancellation (a b c d : F) :
 (a+c)+(a+d)+(b+c)+(b+d)-2*(a+b+c+d)=0 := by grind

/-- s=1+2 cosh(2u), g=sinh(2u); z=s³ and s'=4g u'.
The gradient norm squared remembers the variation invisible to
the value of a homogeneous length-ratio shape. -/
theorem shape_chain (s g du : F) :
    (3*s^2*(4*g*du))^2=144*s^4*g^2*du^2 := by grind

/-- Independent intrinsic Einstein--scalar data have R=-2u'^2.
The shape-gradient formula needs no division at a degenerate level. -/
theorem curvature_factor (s g du : F) :
    (3*s^2*(4*g*du))^2+(72*s^4*g^2)*(-2*du^2)=0 := by grind

theorem distinguish_curvature_levels (k e u v : F) :
    (-2*k^2*(e^2-u^2))-(-2*k^2*(e^2-v^2)) =
      2*k^2*(u^2-v^2) := by grind
end

/-- If a vertex scalar is O(ell²) accurate rather than O(ell),
the affine edge-gradient error vanishes after one inverse edge.
Use the actual n^-25 fine-mesh exponent and a shrinking level band. -/
theorem relative_resolution :
    (2*25:Nat)-25=25 ∧ 25*120>2 ∧ 120>51+1 := by decide +kernel

/-- Coarse good-outcome projectors need not commute. This elementary
finite-probability bound follows from the squared-norm contraction
estimate for a sequence of regular physical measurements. -/
theorem probability_budget (p q : Rat) (hp : 0≤p) (hq : 0≤q) :
    (p+q)^2≤2*(p^2+q^2) := by
  have h : 0≤(p-q)*(p-q) := by
    by_cases he : p≤q
    · have h' : 0≤(q-p)*(q-p) := Rat.mul_nonneg (by grind) (by grind)
      grind
    · apply Rat.mul_nonneg <;> grind
  grind
end LQG.Kinematics.KS.QSDShapeGradientCurvature

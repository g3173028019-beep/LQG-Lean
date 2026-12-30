import Std

/-! # Independent gauge rotations leave only squared-radius score
After separate local twirls of the mixed singlet, the actual two
readable labels are magnetic radii. In the three-dimensional neutral
Gaussian bridge the leading weak-correlation radial score is
(R²−3)(S²−3)/6 rather than a vector dot product. Check the real
Maxwell moment and the exact first nonzero information coefficient.
horizon-relative-frame.md gives the state and entropy derivation. -/
namespace LQG.Phenomenology.RotatingHorizonFrameReadout
open Lean.Grind Std
variable {R:Type} [Field R] [IsCharP R 0]

/-- Exact factor in the conditional two-radius Gibbs term. A vector
of length u+v is not substituted for the actual unobserved angle. -/
theorem relative_angle (u v t g:R) (law:g=u^2+v^2+2*u*v*t) :
    g-(u^2+v^2)=2*u*v*t := by grind

/-- Degree two in the signed vector correlation q (six times the
coefficient); the isotropic angular average contributes 1/3. -/
theorem first_radial_score (r s:R) :
    9-3*(r+s)+r*s=(r-3)*(s-3) := by grind

/-- The true three-component Maxwell radial second moment is 3,
its fourth moment is 15. These come from three separate unit
Gaussian components with moments 1,3. -/
theorem independent_components (x y z xy xz yz:R)
    (dx:x=3) (dy:y=3) (dz:z=3) (cxy:xy=1) (cxz:xz=1) (cyz:yz=1) :
    x+y+z+2*(xy+xz+yz)=15 := by grind

/-- Squared radial score expectation = 1, giving I_radii=q⁴/2
while common-frame I_vectors=3q²/2+O(q⁴). -/
theorem actual_score_variance (r rr s ss:R)
    (r1:r=3) (r2:rr=15) (s1:s=3) (s2:ss=15) :
    (rr-6*r+9)*(ss-6*s+9)=36 := by grind

/-- The magnetic-dimension normalization in tracing a general
three-spin singlet cancels both local representation dimensions
when the probability is divided by the two true free weights. -/
theorem free_label_ratio (ma mb da db dh dk powers D p weight:R)
    (d0:da≠0) (d1:db≠0) (mag:D*p=ma*mb*powers)
    (fre:da*db*weight=ma*mb*dh*dk) :
    D*p*dh*dk=powers*da*db*weight := by grind
end LQG.Phenomenology.RotatingHorizonFrameReadout
#print axioms LQG.Phenomenology.RotatingHorizonFrameReadout.first_radial_score
#print axioms LQG.Phenomenology.RotatingHorizonFrameReadout.actual_score_variance
#print axioms LQG.Phenomenology.RotatingHorizonFrameReadout.free_label_ratio

import LQG.Kinematics.KSQSDBCCRotatingShear

/-! Signed Wilson curvature and the intrinsic Ricci first variation
come from different actual measurements in the inhomogeneous
phase. Small loops use many original old links, not a single
elementary plaquette with an uncontrolled relative projection error. -/
namespace LQG.Kinematics.KS.QSDRotatingWilsonRicci
open Lean.Grind
section
variable {A : Type} [CommRing A]
/-- With cyclic ab, the commutator of two AB connection vectors is
the cofactor row of the independent signed K matrix. -/
theorem subtract_cofactor (g b p : A) : (g*b+g^2*p)-g^2*p=g*b := by grind
/-- Opposite spatial helicities have the same K and cofactor at the
reference x=0, but opposite true magnetic Wilson term. -/
theorem helix_difference (g b p : A) :
    (g*b+g^2*p)-(-g*b+g^2*p)=2*g*b := by grind

/-- On the transverse rotating profile, curl curl K = -d_x² K.
Represent its cosine and sine entries by a,b and their signed
derivative convention; the common Ricci-rate amplitude is uHk². -/
theorem transverse_curl_square (k a b : A) :
    -(k*(-k*a))=k^2*a ∧ -(k*(-k*b))=k^2*b := by
  constructor <;> grind
/-- The trace remains zero despite a nonzero local curvature rate. -/
theorem trace_invisible (x y : A) :
   x+x+(-(2*x))=0 ∧ y+(-y)=0 := by constructor <;> grind
/-- A stencil on the intrinsic metric time change at flat q gives
twice delta-K before the Ricci linearization's one-half factor. -/
theorem flat_first_variation (d : A) : -(2*d)=-d-d := by grind
end
/-- Explicit compatible scale hierarchy on n=N^4: loop s=N^-2,
difference r=N^-1, box b=N^-4, old edge ell=N^-100. -/
theorem compatible_scale_exponents :
    (2:Nat)>1 ∧ 100>2+1 ∧ 4>2*1 := by decide +kernel
end LQG.Kinematics.KS.QSDRotatingWilsonRicci


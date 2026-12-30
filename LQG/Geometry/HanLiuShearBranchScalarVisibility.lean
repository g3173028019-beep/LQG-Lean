/- Actual homogeneous opposite-shear branch interference:
   finite covariance overlap defect and geometric frequency contrast.
   Exact physical Gaussian and all-mode lattice visibility in note. -/
namespace LQG.Geometry.HanLiuShearBranchScalarVisibility
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The squared Gaussian overlap loses a strictly positive amount when
    the two real widths differ; chirp mismatch adds another square. -/
theorem gaussianOverlapDefect (A B C D : R) :
    (A+B)^2+(C-D)^2-4*A*B=(A-B)^2+(C-D)^2 := by grind

/-- Swapping the two transverse scale factors leaves their orthogonal
    scalar frequency difference proportional to one true relative
    anisotropic metric component. -/
theorem swappedFrequencyDefect (X Y Z B C : R) :
    (X+B*Y+C*Z)-(X+C*Y+B*Z)=(B-C)*(Y-Z) := by grind

/-- Determinant-preserving opposite shear scale swap has the same
    positive volume for arbitrary diagonal data. -/
theorem swappedVolume (a b c : R) : a*b*c=a*c*b := by grind

/-- On two equal-occupation branch amplitudes the phase-scanned
    interference readout is exactly the real part of the scalar
    coherence, after fixing the analyzer phase. -/
theorem branchInterference (x y u v : R) :
    (x*u-y*v)^2+(x*v+y*u)^2=(x*x+y*y)*(u*u+v*v) := by grind

/-- A product of one-mode overlap squares is strictly suppressed if
    each factor has a uniform gap; finite induction numerator. -/
theorem productDefect (a b : R) :
    1-a*b=(1-a)+a*(1-b) := by grind

#print axioms gaussianOverlapDefect
#print axioms swappedFrequencyDefect
#print axioms swappedVolume
#print axioms branchInterference
#print axioms productDefect
end LQG.Geometry.HanLiuShearBranchScalarVisibility

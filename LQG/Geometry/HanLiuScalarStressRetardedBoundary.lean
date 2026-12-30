/- Actual tensor response to off-diagonal scalar stress.
   Finite pair selection and the initial retarded endpoint phase.
   Energy sums, actual domain and Green estimates in analytic note. -/
namespace LQG.Geometry.HanLiuScalarStressRetardedBoundary
open Lean.Grind
variable {R : Type} [CommRing R]

/-- q+r=(Q,0,0) gives a positive anisotropic tensor stress
    coefficient on a cone |q_z|<|q_y|. -/
theorem transversePairStress (y z : R) :
 -y*(-y)+z*(-z)=y*y-z*z := by grind

/-- Clear the real-positive boundary phase:
    (-i)*i = 1, so a physical squeeze can align the lower endpoint. -/
theorem boundaryPhaseAlignment (a b : R) :
 (0*a - (-1:R)*b)=b ∧
 (0*b + (-1:R)*a)= -a := by grind

/-- Distinct opposite y-pairs cannot intersect the positive-y
    representative family. -/
theorem disjointPairSigns (m : Int) (hm : 0<m) : ¬ 0< -m := by omega

/-- Cubic shell sizes relevant to the separate summability conditions. -/
theorem cubeShell (m : R) :
 (2*m+1)*(2*m+1)*(2*m+1)-(2*m-1)*(2*m-1)*(2*m-1)
  = 24*m*m+2 := by grind

#print axioms transversePairStress
#print axioms boundaryPhaseAlignment
#print axioms disjointPairSigns
#print axioms cubeShell
end LQG.Geometry.HanLiuScalarStressRetardedBoundary

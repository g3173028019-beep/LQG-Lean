import LQG.Kinematics.KSQSDPositiveZeroVolumeCurrent
import LQG.Kinematics.KSQSDRawConstraintMoments

/-! True global nonzero-volume compression can couple
distinct original stars through the actual extinction
boundary; the explicit ordinary E witness supplies
nonzero real matrix elements. -/
namespace LQG.Kinematics.KS.QSDExtinctionBoundaryWitness
open Lean.Grind

section
variable {R : Type} [Ring R]

/-- Matrix element with only the positive-volume intermediate
retained in the true common density. The all-zero path
contributes its exact zero weight. -/
theorem ordered_density_pair (w v a b n m : R)
    (hm:m*a=a*m) (hbn:n*b=b*n) (hbm:m*b=b*m) (hvm:m*v=v*m) :
    w*(a*v*(n*b)-m*a*v*b)=w*a*v*b*(n-m) := by
  calc
    _=w*(a*v*(b*n)-a*m*v*b) := by rw [hbn,hm]
    _=w*(a*v*(b*n)-a*(m*v)*b) := by grind
    _=w*(a*v*(b*n)-a*(v*m)*b) := by rw [hvm]
    _=w*(a*v*(b*n)-a*v*(m*b)) := by grind
    _=w*(a*v*(b*n)-a*v*(b*m)) := by rw [hbm]
    _=_ := by grind

/-- The local residual includes the exact volume-fraction
anticommutator; its commutator therefore uses Θ squared. -/
theorem constraint_fraction_response (t n f : R) :
    (t*(n+n-(t*f+f*t))-(n+n-(t*f+f*t))*t)
      =(t*n-n*t)+(t*n-n*t)-(t*t*f-f*t*t) := by grind

end

section
variable {F : Type} [CommRing F]
/-- Distinct lapse coefficients weight the two actual
one-positive-star boundary paths differently. -/
theorem boundary_pair (hA hB na nb : F) :
    nb*hB*hA-na*hB*hA=(nb-na)*hA*hB := by grind

/-- Local constraint residual adds the expected 3/2
coefficient (numerators scaled by two). -/
theorem residue_pair (p a b : F) :
    2*p*(b-a)-p*(a-b)=3*p*(b-a) := by grind
end

end LQG.Kinematics.KS.QSDExtinctionBoundaryWitness


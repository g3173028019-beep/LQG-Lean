import Std.Tactic

/-! Compact U(1) horizon topology, finite face cancellation, and
exact consistent split of an unwrapped curvature bridge. -/
namespace LQG.Kinematics.KS.HorizonU1Chern
open Lean.Grind
variable {R : Type} [CommRing R]

def tri (a b c : R) := a+b-c
/-- On an oriented tetrahedral horizon each link cancels in the
total raw lifted boundary. Nonzero Chern charge comes from principal
branches of individual face phases, not their group product. -/
theorem tetra_boundary (a01 a02 a03 a12 a13 a23 : R) :
    tri a12 a23 a13-tri a02 a23 a03+
    tri a01 a13 a03-tri a01 a12 a02=0 := by
  simp only [tri]
  grind

/-- If a smooth curving of Chern k is refined, all branch offsets
sum to the residual discrepancy of the coarse principal estimator. -/
theorem branch_accounting (a b c d r s t u k period : R)
    (h : a+b+c+d=period*k) :
    (a-period*r)+(b-period*s)+(c-period*t)+(d-period*u)
     =period*(k-r-s-t-u) := by grind

/-- Equal area four-way conditional Gaussian refinement, with
centered increments multiplied by 4 to avoid denominators. -/
theorem bridge_split (a b c d : R) :
    let z:=a+b+c+d
    (4*a-z)+(4*b-z)+(4*c-z)+(4*d-z)=0 ∧
    (4*a-z)^2+(4*b-z)^2+(4*c-z)^2+(4*d-z)^2=
      16*(a^2+b^2+c^2+d^2)-4*z^2 := by
  dsimp
  constructor <;> grind

/-- F=4 independent-Haar pushforward has principal Chern charges
(-1,0,1) in weights (1,4,1)/6. Variance agrees with F/12. -/
theorem tetra_face_moments :
    ((-1:Int)*1+0*4+1*1=0) ∧
    (12*((-1:Int)^2*1+0^2*4+1^2*1)=4*6) := by decide

end LQG.Kinematics.KS.HorizonU1Chern

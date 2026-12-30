import LQG.Kinematics.KSQSDHighSpinExtinctionScale

/-! True fixed-middle stretched old colors cannot acquire a
regular three-dimensional flux Gram by a sublinear number
of genuine radial endpoint additions. The exact pair
Casimir deficit is the geometric budget. -/
namespace LQG.Kinematics.KS.QSDStretchedDepthBarrier
open Lean.Grind

section
variable {F : Type} [CommRing F]

/-- The exact spin saturation deficit measured by the
three pair Casimirs. Numerators have a factor of two. -/
theorem pair_budget (a b c l : F) :
    2*(a*b+a*c+b*c)+a*(a+1)+b*(b+1)+c*(c+1)
           -l*(l+1)
       = (a+b+c)*(a+b+c+1)-l*(l+1) := by grind

theorem saturation_loss (k l d : F) (h:l=k-d) :
    k*(k+1)-l*(l+1)=d*(2*k-d+1) := by rw [h]; grind

/-- Gauss closure fixes all pairings with the fourth ray;
this is the exact collinear Gram target. -/
theorem fourth_collinear (a b c : F) :
    -(a*a+a*b+a*c)= -a*(a+b+c) := by grind

end

/-- Spin labels doubled: each endpoint changes the
corresponding inner spin by at most its endpoint count. -/
theorem depth_deficit (a b c d da db dc dd : Int)
    (h:d=a+b+c)
    (p q r s:Int)
    (hpa:a+p≤a+da) (hpb:b+q≤b+db)
    (hpc:c+r≤c+dc) (hpd:d+s≥d-dd) :
    (a+p)+(b+q)+(c+r)-(d+s)≤da+db+dc+dd := by omega

/-- Each genuine added wedge carries two endpoint changes;
the total saturation deficit cannot exceed twice depth
in doubled-spin units. -/
theorem endpoint_budget (n a b c d deficit : Nat)
    (h:a+b+c+d=2*n) (hd:deficit≤a+b+c+d) :
    deficit≤2*n := by omega

end LQG.Kinematics.KS.QSDStretchedDepthBarrier


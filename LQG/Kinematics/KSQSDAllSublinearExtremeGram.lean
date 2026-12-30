import LQG.Kinematics.KSQSDExtremeThinGeometry

/-! Genuine all-sublinear-defect extremal flux geometry
concentration and classical volume matching. -/
namespace LQG.Kinematics.KS.QSDAllSublinearExtremeGram
open Lean.Grind

/-- Exact four-ray Gauss sum of the three equal-small pair
dots, expressed through total spin L=3k-D. -/
theorem exact_pair_mean (k d:Rat) :
    ( (3*k-d)*(3*k-d+1)-3*k*(k+1) )/2 =
      3*(k*k-k*d+(d*d-d)/6):=by grind

/-- Exact leading transverse/collective eigenvalues of the
symmetric three-small-ray expected Gram. -/
theorem gram_eigenvalues (k d:Rat) :
    k*(k+1)-(k*k-k*d+(d*d-d)/6)=k*(d+1)-d*(d-1)/6 ∧
    k*(k+1)+2*(k*k-k*d+(d*d-d)/6)=(3*k-d)*(3*k-d+1)/3:=by grind

/-- Casimir variance budget from true extremal polarization:
D(D+2)-(D-2δ)^2 ≤ 2D+4Dδ. -/
theorem casimir_budget (d e:Rat) (he:0≤e) :
    d*(d+2)-(d-2*e)*(d-2*e)≤2*d+4*d*e:=by
  have hh:=Rat.mul_nonneg he he
  grind [Ring.sub_eq_add_neg,Semiring.left_distrib,Semiring.right_distrib,
    Ring.mul_neg,Ring.neg_mul,CommSemiring.mul_comm]

/-- Exact pair deficit as a polynomial in the real cut
label r=A-a, before normalization by kD. -/
theorem pair_cut_deficit (k r:Rat) :
    k*k-((2*k-r)*(2*k-r+1)-2*k*(k+1))/2=
      (2*k+1/2)*r-r*r/2:=by grind

end LQG.Kinematics.KS.QSDAllSublinearExtremeGram


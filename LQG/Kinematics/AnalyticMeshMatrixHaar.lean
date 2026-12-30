import LQG.Kinematics.AnalyticMeshCoarseHaar
import LQG.Kinematics.UnresolvedWilsonAffineHaarLaw
/-! The Haar functional on the ordinary matrix SU(2), not an assumed
independent law of coarse edges. The native proof works for legitimate
finite joint complex tests. Pinned Mathlib adapter; separate receipt. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticMeshHaar
open MeasureTheory
open WilsonMatrix WilsonMatrix.HiddenLink LQG.Kinematics.AnalyticMesh
def matrixHaar:HaarDomain ℝ ℂ where
 I F:=∫g:SU2,F (quaternion g) ∂H
 admissible F:=Continuous (fun g:SU2=>F (quaternion g))
 constant:=by intro x;simp
 leftTests:=by
   intro F c k
   have cont:Continuous (fun g:SU2=>fromUnit k.val k.property*g):=continuous_const.mul continuous_id
   simpa only [Function.comp_apply,lift_mul] using c.comp cont
 left:=by
   intro F _ k
   simpa only [lift_mul] using integral_mul_left_eq_self (μ:=H) (fun g:SU2=>F (quaternion g)) (fromUnit k.val k.property)
 reverse:=by
   intro F _
   simpa only [quaternion_inv] using integral_inv_eq_self (fun g:SU2=>F (quaternion g)) H
theorem physical_marginals {m:List (LQG.Kinematics.Polymer.Tetra.V ℝ)}(ps:List (SamplePath ℝ m))
 (indep:ps.Pairwise (fun p q=>coarseApart p.f q.f))(F:List (LQG.Kinematics.PetalOrientation.Spin ℝ)→ℂ)
 (valid:legitimate matrixHaar ps.length F):
 (ps.flatMap fineKeys).Nodup ∧ fineJoint matrixHaar (ps.map hands) F=coarseJoint matrixHaar ps.length F:=
 geometry_haar matrixHaar ps indep F valid
#print axioms matrixHaar
#print axioms physical_marginals
end LQG.Kinematics.Graph.AnalyticMeshHaar

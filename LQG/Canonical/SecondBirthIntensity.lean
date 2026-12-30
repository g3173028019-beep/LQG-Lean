import LQG.Canonical.SecondWedgeSum
import LQG.Canonical.SecondActualBirth
/-! Aggregate second intensities with the intermediate first routing
specified. The factor 270 is a sum of resolved channel norms, not a
sum of amplitudes over histories ending on the same unmarked graph.
The particular true nested-germ channel is 2/45 of that intensity. -/
namespace LQG.Canonical.ChildOpen
noncomputable section
open Matrix Finset LQG.Canonical.HalfArray LQG.Geometry.ALFinite
open LQG.Geometry.HalfSpinActual (B)
def masked (v:Rows→ℂ) (r:Rows):ℂ:=(SixChild.maskedProj*ᵥ(fun p=>v (r.1,p))) r.2
theorem masked_split (v:Rows→ℂ):masked v=∑k:Fin 3,(k.val:ℂ) •resolved k v:=by
  funext r
  let f:Index 6→ℂ:=fun p=>v (r.1,p)
  have m:SixChild.maskedProj*ᵥf=∑k:Fin 3,(k.val:ℂ) •bands k f:=by
    conv_lhs=>right;rw [←resolve f]
    simp only [mulVec_add,on_masked,Fin.sum_univ_three]
  exact congrFun m r.2
theorem masked_mean (old:ℝ) (v w:B→ℂ) (hw:gauss leg w):
    star (bornVec old v) ⬝ᵥmasked (bornVec old w)=((15*old^2:ℝ):ℂ)*(star v ⬝ᵥw):=by
  rw [masked_split,dotProduct_sum]
  simp only [dotProduct_smul,smul_eq_mul,magnetic_weight _ _ _ _ hw,Fin.sum_univ_three]
  norm_num [mass];ring
theorem row_gauss (old:ℝ) (w:B→ℂ) (hw:gauss leg w) (d:Fin 6):gauss leg (row old w d):=by
  have h:=lift_gauss (perm (route d) w) (perm_gauss _ _ hw)
  intro a
  change (∑j:Fin 6,leg j a)*ᵥ(((Real.sqrt 2*old:ℝ):ℂ) •lift (perm (route d) w))=0
  rw [mulVec_smul,h a,smul_zero]
def labeledRate (old new:ℝ) (v w:B→ℂ):ℂ:=
  ∑d:Fin 6,Iterate.rate new (row old v d) (row old w d)
theorem labeled_rate (old new:ℝ) (v w:B→ℂ) (hw:gauss leg w):
    labeledRate old new v w=((270*old^2*new^2:ℝ):ℂ)*(star v ⬝ᵥw):=by
  have a:(∑d:Fin 6,star (row old v d) ⬝ᵥrow old w d)=star (bornVec old v) ⬝ᵥbornVec old w:=by
    unfold dotProduct;rw [Fintype.sum_prod_type];rfl
  have b:(∑d:Fin 6,star (row old v d) ⬝ᵥ(SixChild.maskedProj*ᵥrow old w d))=star (bornVec old v) ⬝ᵥmasked (bornVec old w):=by
    unfold dotProduct;rw [Fintype.sum_prod_type];rfl
  unfold labeledRate
  simp_rw [Iterate.outgoing _ _ _ (row_gauss _ _ hw _)]
  rw [←Finset.mul_sum,sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,a,b,born_norm _ _ _ hw,masked_mean _ _ _ hw]
  push_cast;ring
theorem nested_share (old new:ℝ) (v w:B→ℂ) (hw:gauss leg w):
    jointSecond old new v w=(2/45:ℂ)*labeledRate old new v w:=by
  rw [escaped_norm _ _ _ _ hw,labeled_rate _ _ _ _ hw];push_cast;ring
#print axioms masked_mean
#print axioms labeled_rate
#print axioms nested_share
end
end LQG.Canonical.ChildOpen

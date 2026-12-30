import LQG.Continuum.HanTransferRows
/-! Identification of the actual periodic cubical action with one time slice. The temporal link survives; only the time translation of sites is identity. -/
noncomputable section
open Set Complex Finset MeasureTheory
open scoped ComplexConjugate
namespace LQG.Continuum.HanReflect
open CubeStar HanPolar LQG.SpinFoam LQG.SpinFoam.LightlikePort
variable {S:Type*}[Fintype S][AddCommGroup S]
private theorem first_offset (D:Fin 3→S)(d:Plane)(k:Fin 4):
 (siteStep (spacetime D) d k).1=siteStep (base D) d k:=by
  fin_cases d <;>fin_cases k <;>simp [siteStep,spacetime,base,firstAxis,secondAxis,Prod.mk_add_mk] <;> rfl
theorem one_period_action (D:Fin 3→S)(A:ℕ)(l g:ℝ)(X:Layer S):
 fullModel (base D) A l g X=spatial D A l g X*bond D A l g X X:=by
  have same(p:pairV S):pairField X X p=X p.1:=by simp [pairField]
  have one (a:S)(j:Fin 3):microFace (spacetime D) A l g (a,0) (tx j) (pinned (pairField X X)) 1=microFace (base D) A l g a (tx j) (pinned X) 1:=by
    apply congrArg (BoostRadial.observe A l);funext i;simp only [readSpin,ringWord,pure_factor,same,Prod.fst_add,first_offset]
  unfold fullModel microModel spatial bond;simp_rw [split_planes,one];rw [Finset.prod_mul_distrib]
theorem one_period_sum (D:Fin 3→S){A:ℕ}{l g:ℝ}(F:Features (seam D A l g false))(X:Layer S):
 (∑j,oneRow D F j j X)=fullModel (base D) A l g X:=by
  rw [one_period_action,physical_bond_sum D F,Finset.mul_sum];apply sum_congr rfl;intro j _;unfold oneRow;ring
#print axioms one_period_sum
end LQG.Continuum.HanReflect

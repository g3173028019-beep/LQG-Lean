import LQG.SpinFoam.RepairGreenAngularDistance
import LQG.SpinFoam.FrameCartanMidpoint
import LQG.SpinFoam.BoundaryCoherentBasis
namespace LQG.SpinFoam.Magnetic
open Complex Matrix MeasureTheory Set Real LightlikePort Edge
open LQG.Kinematics.Graph
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 450000

def greenTurn:SU2:=Edge.lift ((0:ℂ),1) (by norm_num [sizeSq])
lemma green_turn_conj(r:ℝ):SL2C.ofSU2 greenTurn*diagR r*SL2C.ofSU2 greenTurn⁻¹=diagR (-r):=by
  have h:SL2C.ofSU2 greenTurn*diagR r=diagR (-r)*SL2C.ofSU2 greenTurn:=by
    apply Subtype.ext
    change greenTurn.val*(diagR r).val=(diagR (-r)).val*greenTurn.val
    ext i j;fin_cases i <;> fin_cases j <;>
      simp [coe_diagR,greenTurn,Edge.lift,Matrix.mul_apply,Fin.sum_univ_two,neg_div]
  rw [h,mul_assoc,←map_mul,mul_inv_cancel,map_one,mul_one]

theorem green_positive_cartan(G:Frame):
    ∃u v:SU2,G=SL2C.ofSU2 u*diagR (Real.arcosh (coshDist G))*SL2C.ofSU2 v:=by
  obtain ⟨u,v,s,h⟩:=exists_cartan G
  have c:Real.arcosh (coshDist G)=|s|:=by rw [h,coshDist_cartan,←Real.cosh_abs,Real.arcosh_cosh (abs_nonneg _)]
  rw [c]
  rcases le_total 0 s with pos|neg
  · rw [abs_of_nonneg pos];exact ⟨u,v,h⟩
  · refine ⟨u*greenTurn,greenTurn⁻¹*v,?_⟩
    have t:SL2C.ofSU2 greenTurn*diagR (|s|)*SL2C.ofSU2 greenTurn⁻¹=diagR s:=by
      rw [green_turn_conj,abs_of_nonpos neg,neg_neg]
    rw [h,←t]
    simp [mul_assoc]


#print axioms green_positive_cartan
end
end LQG.SpinFoam.Magnetic

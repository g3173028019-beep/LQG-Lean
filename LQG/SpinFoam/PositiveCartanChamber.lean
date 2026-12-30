import LQG.SpinFoam.PhysicalFaceReturn
import LQG.SpinFoam.FixedRaysHaar

/-! Constructive Weyl reflection for the signed KAK decomposition.
The canonical rapidity arcosh(coshDist G) may be selected without assuming
evenness of a *complex* spin-foam amplitude. -/
namespace LQG.SpinFoam.Magnetic
open LQG.Kinematics LQG.Kinematics.Graph Edge Laplace LightlikePort Complex Matrix
noncomputable section

def chamberTurn:SU2:=Edge.lift ((0:ℂ),1) (by norm_num [sizeSq])
theorem chamber_swap (r:ℝ):embed chamberTurn*cartanFrame r=cartanFrame (-r)*embed chamberTurn:=by
  apply Subtype.ext
  change chamberTurn.val*(cartanFrame r).val=(cartanFrame (-r)).val*chamberTurn.val
  ext i j;fin_cases i <;> fin_cases j <;>
    simp [cartanFrame,embed,SL2C.coe_ofSU2,chamberTurn,Edge.lift,Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,neg_div]
theorem chamber_conjugates (r:ℝ):embed chamberTurn*cartanFrame r*embed chamberTurn⁻¹=cartanFrame (-r):=by
  rw [chamber_swap,mul_assoc];simp [embed]

theorem exists_positive_cartan(G:Frame):
  ∃u v:SU2,G=embed u*cartanFrame (Real.arcosh (coshDist G))*embed v:=by
  obtain ⟨u,v,s,h⟩:=exists_cartan G
  have c:Real.arcosh (coshDist G)=|s|:=by rw [h,coshDist_cartan,←Real.cosh_abs,Real.arcosh_cosh (abs_nonneg _)]
  rw [c];rw [cartan_bridge] at h
  rcases le_total 0 s with pos|neg
  · rw [abs_of_nonneg pos];exact ⟨u,v,h⟩
  · refine ⟨u*chamberTurn,chamberTurn⁻¹*v,?_⟩
    have t:embed chamberTurn*cartanFrame |s| *embed chamberTurn⁻¹=cartanFrame s:=by rw [chamber_conjugates,abs_of_nonpos neg,neg_neg]
    rw [h,←t];simp [embed,mul_assoc]

#print axioms exists_positive_cartan
end
end LQG.SpinFoam.Magnetic

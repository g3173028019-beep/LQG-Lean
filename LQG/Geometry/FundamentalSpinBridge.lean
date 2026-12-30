import LQG.Geometry.SpinParity

namespace LQG.Geometry.FundamentalSpinBridge
noncomputable section
open Matrix Finset
open Lightlike.SU2
open LQG.Kinematics.Graph.SpinDiff
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.SpinParity

def stringOne : Str 1 ≃ Fin 2 where
  toFun s:=s 0
  invFun k:=fun _=>k
  left_inv s:=by funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; rfl
  right_inv _:=rfl

theorem downs_one (s:Str 1) : downs s=(s 0).val := by
  have hu : (Finset.univ:Finset (Fin 1))={0} := by ext i; simp [Subsingleton.elim i (0:Fin 1)]
  have hs : ∀ k : Fin 2, k=0 ∨ k=1 := by decide
  rcases hs (s 0) with h|h <;> simp [downs,hu,h,Finset.filter_singleton]

theorem clsCard_one (k:Fin 2) : clsCard 1 k=1 := by
  have hh : cls 1 k={fun _=>k} := by
    ext s
    simp only [cls,mem_filter,mem_univ,true_and,downs_one,Fin.val_inj,mem_singleton]
    constructor
    · intro h; funext i; have hi:i=0:=Subsingleton.elim _ _; subst i; exact h
    · intro h; exact congrFun h 0
  simp [clsCard,hh]

theorem emb_one (s:Str 1) (k:Fin 2) : emb 1 s k=if s 0=k then 1 else 0 := by
  simp [emb_apply,downs_one,Fin.val_inj,nrm,clsCard_one]

theorem full_one (A:Two) (s t:Str 1) : full 1 A s t=A (s 0) (t 0) := by
  simp [full,Fin.sum_univ_one,slot_entry]

theorem small_one (A:Two) : small 1 A=A := by
  ext i j
  simp only [small,Matrix.mul_apply,Matrix.conjTranspose_apply,emb_one,full_one]
  simp_rw [←stringOne.symm.sum_comp]
  fin_cases i <;>fin_cases j <;>simp [stringOne,Fin.sum_univ_two]

theorem real_fundamental_spin (a:Axis) : localSpin 1 a=half (index a) := small_one _

#print axioms clsCard_one
#print axioms emb_one
#print axioms small_one
#print axioms real_fundamental_spin
end
end LQG.Geometry.FundamentalSpinBridge

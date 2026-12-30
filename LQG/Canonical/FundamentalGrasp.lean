import LQG.Geometry.PhysicalGraspCasimir
import LQG.Kinematics.SpinSlotFierz

/-! The physical spin-½ generator is the Pauli generator, not a second,
postulated action: prove the normalized symmetric-tensor compression
at n=1 explicitly and use the two-slot Fierz relation. -/
namespace LQG.Canonical.FundGrasp
noncomputable section
open Matrix Finset Lightlike.SU2 LQG.Kinematics.Graph.SpinDiff
open LQG.Geometry.PauliGrasp LQG.Geometry.ActualAL LQG.Geometry.SpinParity
open LQG.Geometry.FiniteLegGauss LQG.Geometry.GeneralGraspCasimir LQG.Geometry.PhysicalGraspCasimir
set_option backward.isDefEq.respectTransparency false

def evalEquiv : Str 1 ≃ Fin 2 where
  toFun s := s 0
  invFun j := fun _=>j
  left_inv s := funext fun i => congrArg s (Subsingleton.elim 0 i)
  right_inv _ := rfl

theorem one_down (s:Str 1) : downs s=(s 0).val :=by
  have h : (univ : Finset (Fin 1))={0} := by decide
  simp only [downs,h]
  have cases2 (b:Fin 2): b=0 ∨ b=1 := by fin_cases b <;> simp
  rcases cases2 (s 0) with h|h <;> simp [Finset.filter_singleton,h]

theorem one_norm (k:Fin 2) : nrm 1 k=1 :=by
  have h : clsCard 1 k=1 :=by fin_cases k <;> decide
  simp [nrm,h]

theorem one_emb (s:Str 1) (k:Fin 2) : emb 1 s k=if s 0=k then 1 else 0:=by
  simp [emb_apply,one_down,one_norm,Fin.val_inj]

theorem one_full (a:Two) (s t:Str 1): full 1 a s t=a (s 0) (t 0) :=by
  simp [full,slot,tensor,oneAt]

theorem fundamental_generator (a:Two): small 1 a =a :=by
  have reduceSum (f:Str 1→ℂ) : ∑s,f s=∑k:Fin 2,f (fun _=>k) := (Equiv.sum_comp evalEquiv.symm f).symm
  ext i j
  simp only [small,Matrix.mul_apply,Matrix.conjTranspose_apply,one_emb,one_full,reduceSum]
  simp [apply_ite,ite_mul]

abbrev halfSpin {n:ℕ} (_i:Fin n):ℕ:=1
theorem actual_half_slot {n:ℕ} (i:Fin n) (c:Axis):
    geomLegs halfSpin i c=slot i (half (index c)) :=by
  rw [slot_is_place]
  change LQG.Geometry.FiniteLegLift.place (fun _:Fin n=>Fin 2) i (small 1 (half (index c)))=_
  rw [fundamental_generator]

theorem half_dot {n:ℕ} (i j:Fin n) :
    dot (geomLegs halfSpin i) (geomLegs halfSpin j)=dotted i j :=by
  simp [dot,dotted,actual_half_slot,index]

theorem fundamental_swap {n:ℕ} {i j:Fin n} (h:i≠j) (v:Str n→ℂ) (s:Str n) :
    (pairCas (geomLegs halfSpin i) (geomLegs halfSpin j)*ᵥv) s=v s+v (s∘Equiv.swap i j) :=by
  rw [pair_decompose _ _ (fun a=>legs_commute halfSpin i j h a a),geom_leg_casimir,geom_leg_casimir,half_dot]
  simp only [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul,exchange_action h,spinCoeff,halfSpin]
  push_cast; ring

#print axioms fundamental_generator
#print axioms fundamental_swap
end
end LQG.Canonical.FundGrasp

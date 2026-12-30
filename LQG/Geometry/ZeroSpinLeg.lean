import LQG.Geometry.HighValenceChannelRank
import Mathlib.LinearAlgebra.Matrix.Reindex

namespace LQG.Geometry.ZeroSpinLeg
noncomputable section
open Matrix Finset
open LQG.Geometry.ALFinite LQG.Geometry.ActualAL
open LQG.Geometry.FiniteLegLift (place)
open LQG.Geometry.FiniteLegGauss (lifted)
open LQG.Geometry.SpinParity (localSpin)
open LQG.Geometry.PauliGrasp (Axis)
open LQG.Geometry.HighValenceChannelRank (extend)
variable {ι:Type} [Fintype ι] [DecidableEq ι]

abbrev addZero (n:ι→ℕ) := extend n 0

def drop (n:ι→ℕ) : SpinBasis (addZero n)≃SpinBasis n where
  toFun p:=fun i=>p (some i)
  invFun p:=fun i=>match i with | none=>0 | some j=>p j
  left_inv p:=by
    funext i
    cases i with
    | none=>change (0:Fin 1)=p none;exact Subsingleton.elim _ _
    | some i=>rfl
  right_inv p:=rfl

def extendOp (n:ι→ℕ) : Mat (SpinBasis n) ≃⋆ₐ[ℝ] Mat (SpinBasis (addZero n)) := Matrix.reindexStarAlgEquiv ℝ ℂ (drop n).symm

theorem extend_entry (n:ι→ℕ) (A:Mat (SpinBasis n)) (p q:SpinBasis (addZero n)) : extendOp n A p q=A (drop n p) (drop n q) := rfl

theorem extend_smul (n:ι→ℕ) (z:ℂ) (A:Mat (SpinBasis n)) : extendOp n (z •A)=z •extendOp n A := rfl

def extendVec (n:ι→ℕ) (v:SpinBasis n→ℂ) : SpinBasis (addZero n)→ℂ := fun p=>v (drop n p)

theorem extendVec_inj (n:ι→ℕ) : Function.Injective (extendVec n) := by
  intro v w h
  funext p
  have hp:=congrFun h ((drop n).symm p)
  simpa [extendVec] using hp

theorem extend_action (n:ι→ℕ) (A:Mat (SpinBasis n)) (v:SpinBasis n→ℂ) : extendOp n A*ᵥextendVec n v=extendVec n (A*ᵥv) := by
  funext p
  exact (drop n).sum_comp (fun q=>A (drop n p) q*v q)

theorem local_zero (a:Axis) : localSpin 0 a=0 := by
  simp [localSpin,LQG.Kinematics.Graph.SpinDiff.J,LQG.Kinematics.Graph.SpinDiff.small,LQG.Kinematics.Graph.SpinDiff.full]

theorem none_flux (n:ι→ℕ) (a:Axis) : geomLegs (addZero n) none a=0 := by
  change place (dim (addZero n)) none (localSpin 0 a)=0
  rw [local_zero]
  ext p q;unfold place;split_ifs <;> rfl

theorem some_flux (n:ι→ℕ) (i:ι) (a:Axis) : geomLegs (addZero n) (some i) a=extendOp n (geomLegs n i a) := by
  ext p q
  have h : (∀k:Option ι,k≠some i→p k=q k) ↔ (∀k:ι,k≠i→drop n p k=drop n q k) := by
    constructor
    · intro h k hk
      exact h (some k) (fun he=>hk (Option.some.inj he))
    · intro h k hk
      cases k with
      | none=>exact @Subsingleton.elim (Fin 1) (inferInstance : Subsingleton (Fin 1)) (p none) (q none)
      | some k=>exact h k (fun he=>hk (congrArg some he))
  simp only [extend_entry,geomLegs,lifted,place]
  by_cases hbase:∀k:ι,k≠i→drop n p k=drop n q k
  · rw [if_pos (h.mpr hbase),if_pos hbase]
    rfl
  · rw [if_neg (fun hfull=>hbase (h.mp hfull)),if_neg hbase]

theorem total_flux (n:ι→ℕ) (a:Axis) : (∑i:Option ι,geomLegs (addZero n) i a)=extendOp n (∑i:ι,geomLegs n i a) := by
  rw [Fintype.sum_option,none_flux,zero_add,map_sum]
  simp_rw [some_flux]

theorem gauss_consistency (n:ι→ℕ) (v:SpinBasis n→ℂ) : gauss (geomLegs (addZero n)) (extendVec n v) ↔ gauss (geomLegs n) v := by
  constructor
  · intro h a
    have hh:=h a
    rw [total_flux,extend_action] at hh
    have hz:extendVec n (fun _=>0)=0 := rfl
    rw [←hz] at hh
    exact extendVec_inj n hh
  · intro h a
    rw [total_flux,extend_action,h a]
    rfl

#print axioms local_zero
#print axioms some_flux
#print axioms gauss_consistency
end
end LQG.Geometry.ZeroSpinLeg

import LQG.Kinematics.SpinCartesianFlux
import LQG.Geometry.ALFinite

namespace LQG.Geometry.SpinParity
noncomputable section
open Matrix Finset
open Lightlike.SU2 (Str emb emb_apply star_nrm)
open LQG.Kinematics.Graph.SpinDiff
open LQG.Geometry.PauliGrasp

theorem emb_real (n : ℕ) (s : Str n) (k : Fin (n+1)) :
    star (emb n s k)=emb n s k := by
  rw [emb_apply]
  split_ifs <;> simp [star_nrm]

theorem emb_conj (n : ℕ) : (emb n).map (starRingEnd ℂ)=emb n := by
  ext s k
  exact emb_real n s k

theorem embH_conj (n : ℕ) : (emb n)ᴴ.map (starRingEnd ℂ)=(emb n)ᴴ := by
  ext k s
  change star (star (emb n s k))=star (emb n s k)
  rw [star_star,emb_real]

theorem slot_conj {n : ℕ} (i : Fin n) (a : Two) :
    (slot i a).map (starRingEnd ℂ)=slot i (a.map (starRingEnd ℂ)) := by
  ext s t
  change starRingEnd ℂ (slot i a s t)=slot i (a.map (starRingEnd ℂ)) s t
  rw [slot_entry,slot_entry,map_mul,map_prod]
  congr 1
  apply prod_congr rfl
  intro j _
  by_cases h : s j=t j <;> simp [Matrix.one_apply,h]

theorem full_conj (n : ℕ) (a : Two) :
    (full n a).map (starRingEnd ℂ)=full n (a.map (starRingEnd ℂ)) := by
  ext s t
  simp only [Matrix.map_apply,full,Matrix.sum_apply,map_sum]
  apply sum_congr rfl
  intro i _
  exact congrFun (congrFun (slot_conj i a) s) t

theorem small_conj (n : ℕ) (a : Two) :
    (small n a).map (starRingEnd ℂ)=small n (a.map (starRingEnd ℂ)) := by
  simp only [small,Matrix.map_mul,emb_conj,embH_conj,full_conj]

def parity : Cartesian→ℝ
  | .x => 1
  | .y => -1
  | .z => 1

theorem half_conj (c : Cartesian) :
    (half c).map (starRingEnd ℂ)=(parity c:ℂ) • half c := by
  cases c <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [half,parity,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Complex.conj_I] <;> simp [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ _] <;> ring

theorem J_conj (n : ℕ) (c : Cartesian) :
    (J n c).map (starRingEnd ℂ)=(parity c:ℂ) • J n c := by
  simp only [LQG.Kinematics.Graph.SpinDiff.J,small_conj,half_conj,small_smul]

def index : Axis→Cartesian
  | .x => .x
  | .y => .y
  | .z => .z

def localSpin (n : ℕ) (a : Axis) := J n (index a)

theorem local_herm (n : ℕ) (a : Axis) : (localSpin n a)ᴴ=localSpin n a := J_hermitian _ _
theorem local_x (n : ℕ) : ALFinite.cjM (localSpin n .x)=localSpin n .x := by
  simpa [localSpin,index,parity] using J_conj n .x
theorem local_y (n : ℕ) : ALFinite.cjM (localSpin n .y)=-localSpin n .y := by
  simpa [localSpin,index,parity] using J_conj n .y
theorem local_z (n : ℕ) : ALFinite.cjM (localSpin n .z)=localSpin n .z := by
  simpa [localSpin,index,parity] using J_conj n .z

#print axioms emb_real
#print axioms slot_conj
#print axioms small_conj
#print axioms J_conj
#print axioms local_x
#print axioms local_y
#print axioms local_z
end
end LQG.Geometry.SpinParity

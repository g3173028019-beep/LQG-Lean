import LQG.Kinematics.RepairHeronDensityTaylorProbes
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The genuine finite-history graph sum bound used by the old raw
QSD E/T estimates. A finite row/column count of actual nonzero graph
blocks gives the Schur bound in the Hilbert norm; no factor equal to
the number of magnetic states or history words is introduced. -/
noncomputable section
namespace LQG.Kinematics.HeronPhysicalBand
open scoped InnerProductSpace

variable {Hist : Type*} (cut:Hist→Cut)
abbrev HistoryBlock (s:Hist) := EuclideanSpace ℂ (Fin ((cut s).dimension))

/-- Actual finite history block sum on the prescribed support. -/
def blockSum (B:∀ i j:Hist, HistoryBlock cut j →L[ℂ] HistoryBlock cut i)
    (parents:Hist→Finset Hist) (x:∀ j,HistoryBlock cut j) (i:Hist) : HistoryBlock cut i :=
  ∑ j∈parents i, B i j (x j)

private theorem cauchy_card {I:Type*} (s:Finset I) (f:I→ℝ) :
    (∑ i∈s, f i)^2 ≤ (s.card:ℝ)*(∑ i∈s, (f i)^2) := by
  simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _=> (1:ℝ)) f

theorem finite_row_norm (B:∀ i j:Hist, HistoryBlock cut j→L[ℂ]HistoryBlock cut i)
    (parents:Hist→Finset Hist) (x:∀ j,HistoryBlock cut j) (i:Hist)
    (R:ℕ) (L:ℝ) (hL:0≤L) (hR:(parents i).card≤R)
    (hB:∀ j∈parents i, ‖B i j‖≤L) :
    ‖blockSum cut B parents x i‖^2≤(R:ℝ)*L^2*(∑ j∈parents i, ‖x j‖^2) := by
  have hnorm : ‖blockSum cut B parents x i‖≤∑ j∈parents i, L*‖x j‖ := by
    unfold blockSum
    calc
      _≤∑ j∈parents i, ‖B i j (x j)‖ := norm_sum_le _ _
      _≤_ := Finset.sum_le_sum (fun j hj=>
        ((B i j).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB j hj) (norm_nonneg _)))
  have hnorm2 := (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg (fun _ _=>by positivity))).mpr hnorm
  have hcs := cauchy_card (parents i) (fun j=>L*‖x j‖)
  simp only [mul_pow,← Finset.mul_sum] at hcs
  have hcard : ((parents i).card:ℝ)≤(R:ℝ) := by exact_mod_cast hR
  calc
    _≤L^2*(∑ j∈parents i,‖x j‖)^2 := by simpa only [← Finset.mul_sum,mul_pow] using hnorm2
    _≤((parents i).card:ℝ)*(L^2*(∑ j∈parents i,‖x j‖^2)) := hcs
    _≤(R:ℝ)*(L^2*(∑ j∈parents i,‖x j‖^2)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _=_ := by ring

/-- Exact Hilbert block Schur inequality for the finite support. The
blocks B_ij are the genuine physical magnetic-history Hilbert maps,
and parents lists only actual graph parent edges. R and C are the
old graph combinatorial row/column budgets. -/
theorem genuine_history_block_schur [DecidableEq Hist]
    (B:∀ i j:Hist, HistoryBlock cut j→L[ℂ]HistoryBlock cut i)
    (parents:Hist→Finset Hist) (x:∀ j,HistoryBlock cut j)
    (out inp:Finset Hist) (R C:ℕ) (L:ℝ) (hL:0≤L)
    (hrow:∀ i∈out,(parents i).card≤R)
    (hcol:∀ j∈inp,(out.filter (fun i=>j∈parents i)).card≤C)
    (hparent:∀ i∈out,parents i⊆inp)
    (hB:∀ i∈out,∀ j∈parents i, ‖B i j‖≤L) :
    (∑ i∈out, ‖blockSum cut B parents x i‖^2)≤
      (R:ℝ)*(C:ℝ)*L^2*(∑ j∈inp,‖x j‖^2) := by
  have hrows : (∑ i∈out, ‖blockSum cut B parents x i‖^2)≤
      (R:ℝ)*L^2*(∑ i∈out,∑ j∈parents i,‖x j‖^2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi=>finite_row_norm cut B parents x i R L hL (hrow i hi) (hB i hi))
  have hflip : (∑ i∈out,∑ j∈parents i,‖x j‖^2)=
      ∑ j∈inp, ((out.filter (fun i=>j∈parents i)).card:ℝ)*‖x j‖^2 := by
    have h (i:Hist) (hi:i∈out) : ∑ j∈parents i,‖x j‖^2=
        ∑ j∈inp, if j∈parents i then ‖x j‖^2 else 0 := by
      rw [← Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr (hparent i hi)]
    calc
      _=∑ i∈out,∑ j∈inp, if j∈parents i then ‖x j‖^2 else 0 :=
        Finset.sum_congr rfl h
      _=∑ j∈inp,∑ i∈out, if j∈parents i then ‖x j‖^2 else 0 := Finset.sum_comm
      _=_ := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.sum_filter]
        simp
  rw [hflip] at hrows
  have hcol' : (∑ j∈inp, ((out.filter (fun i=>j∈parents i)).card:ℝ)*‖x j‖^2)≤
      (C:ℝ)*(∑ j∈inp,‖x j‖^2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcol j hj) (sq_nonneg _)
  exact hrows.trans ((mul_le_mul_of_nonneg_left hcol' (by positivity)).trans_eq (by ring))

#print axioms finite_row_norm
#print axioms genuine_history_block_schur
end LQG.Kinematics.HeronPhysicalBand

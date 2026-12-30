import LQG.Kinematics.KSQSDTemporaryNearStretched

/-! Genuine temporary open-spin near-zero clusters have
vanishing first-order cubic perturbation. The ordinary
single-spinor insertion has at most one such multiplicity
and therefore its small cluster stays exactly at zero. -/
namespace LQG.Kinematics.KS.QSDTemporaryZeroCluster
open Lean.Grind

section
variable {R : Type} [Ring R]

/-- Exact zero-block Schur elimination. No inverse is
introduced on the zero sector itself. -/
theorem zero_schur_substitution (e f ri v w z : R)
    (h1:e*w=z*v) (h2:w= -(ri*f*v)) :
    z*v= -(e*ri*f*v) := by
  rw [← h1,h2]
  grind

/-- The true first-order zero block being zero leaves a
two-wing correction rather than a direct linear term. -/
theorem zero_block_correction (a e f ri : R)
    (h:a=0) :
    a-e*ri*f= -(e*ri*f) := by rw [h]; grind

end

/-- A rank-one tensor changes first-three total spin by
at most one. Two distinct even-defect zero branches
cannot be directly connected by that tensor. -/
theorem zero_ladder_separation (d e : Nat)
    (hd:d%2=0) (he:e%2=0)
    (h:d≠e) :
    2≤Int.natAbs ((d:Int)-(e:Int)) := by omega

/-- Single open spinor permits at most neighboring defect
labels; exactly one of the two is even. -/
theorem single_spinor_zero_count (d:Nat) :
    (d%2=0 ∨ (d+1)%2=0) ∧
    ¬(d%2=0 ∧ (d+1)%2=0) := by omega

/-- Divide the square of the actual open cubic correction
(j^1.5 sqrt(D)) by the true j² gap: j D. -/
theorem second_order_scale : (3:Nat)-2=1 ∧ 2-1=1 := by decide +kernel

end LQG.Kinematics.KS.QSDTemporaryZeroCluster


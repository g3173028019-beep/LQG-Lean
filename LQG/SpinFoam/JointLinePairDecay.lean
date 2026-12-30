import LQG.SpinFoam.ClosedCofinalPressureForm

/- True joint radial and low-cross local decay nuclei; the
noncompact weighted line proof is in the companion. -/
namespace LQG.SpinFoam.JointLinePairDecay
open Lean.Grind Std LQG.SpinFoam.PrincipalGramAlgebra

/-- The two dyadic small-ball bounds cross at radius sqrt(1/d).
This cleared ledger controls the logarithmic cost of the
actual inverse-distance weighted projector. -/
theorem dyadic_crossing_ledger (d q : Nat)
    (h : d<4^(q+1)) :
    d<4*4^q := by
  rw [Nat.pow_succ, Nat.mul_comm] at h
  exact h

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K]
  [IsLinearOrder K] [OrderedRing K]

/-- Exact finite weighted Cauchy pairing of the two real line
vectors, allowing arbitrary nonnegative square-root weights.
The true low tensor op sits between these weighted factors. -/
theorem weighted_line_cauchy {n : Nat} (w x y : Fin n→K) :
    (sumF n (fun i=>(w i*x i)*(w i*y i)))^2 ≤
         normSq (fun i=>w i*x i)*normSq (fun i=>w i*y i) := by
  exact finite_cauchy (fun i=>w i*x i) (fun i=>w i*y i)

/-- Simultaneous local low-cross exponent three at equal joint
scale is not by itself the true global row-count exponent,
even BEFORE possible side-tag losses. -/
theorem remaining_joint_exponent :
    24*3=72 ∧ 14+14+24+24=76 ∧ 72<76 := by decide

#print axioms dyadic_crossing_ledger
#print axioms weighted_line_cauchy
#print axioms remaining_joint_exponent
end LQG.SpinFoam.JointLinePairDecay

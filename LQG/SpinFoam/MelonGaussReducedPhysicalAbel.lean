import LQG.SpinFoam.MelonGaussReducedSeries
import LQG.SpinFoam.MelonReducedLocalLimit

/-! Exact cut-resummed physical vacuum-exterior two-vertex amplitude.
Removing terms of zero invariant-node rank is justified after the
individual original spin integrations, by the four-node Ward
identity, not pointwise. Only then is the support-restricted integrand
resummed at the chart cut products; the same global positive integrable
mass dominates its absolute spin series. -/
namespace LQG.SpinFoam.Melon
open Complex Finset MeasureTheory Filter
noncomputable section

def chartPhysical (q γ : ℝ) (A B : Boundary) (ca cb : ℕ) (t : XY) : ℂ :=
  reducedPre γ (fun _=>0) ca cb*reducedBase γ (fun _=>0) A B t *
    cutRational (fun e=>(q:ℂ)*returnPhase γ t e)

def supportTerm (q γ : ℝ) (A B : Boundary) (ca cb : ℕ) (n : Melon.Spins) (t : XY) : ℂ :=
  if rankAllowed n then regulated3 q γ (fun _=>0) A B ca cb n t else 0

lemma support_integral (q γ : ℝ) (A B : Boundary) (ca cb : ℕ) (n : Melon.Spins) :
    damp q n*pairTerm γ (fun _=>0) A B ca cb n=∫t,supportTerm q γ A B ca cb n t ∂V := by
  by_cases h : rankAllowed n
  · simpa only [supportTerm,h,if_true] using damped_reduced q γ (fun _=>0) A B ca cb n
  · have Z : pairTerm γ (fun _=>0) A B ca cb n=0 := by
      by_contra hz
      exact h (actual_vacuum_rank_one γ A B ca cb n hz)
    simp [supportTerm,h,Z]

lemma support_meas (q γ : ℝ) (A B : Boundary) (ca cb : ℕ) (n : Melon.Spins) :
    Measurable (supportTerm q γ A B ca cb n) := by
  unfold supportTerm
  split
  · exact reg3_meas q γ (fun _=>0) A B ca cb n
  · exact measurable_const

lemma support_bound (q γ : ℝ) (q0 : 0≤q) (A B : Boundary) (ca cb : ℕ) (n : Melon.Spins) (t : XY) :
    ‖supportTerm q γ A B ca cb n t‖≤
      (‖reducedPre γ (fun _=>0) ca cb‖*pairVolume t)*major q n := by
  unfold supportTerm
  split
  · exact reg3_bound q γ q0 (fun _=>0) A B ca cb n t
  · rw [norm_zero]
    unfold major;positivity [volume_pos t,dim_pos]

lemma support_point (q γ : ℝ) (q0 : 0≤q) (q1 : q<1)
    (A B : Boundary) (ca cb : ℕ) (t : XY) :
    HasSum (fun n : Melon.Spins=>supportTerm q γ A B ca cb n t) (chartPhysical q γ A B ca cb t) := by
  let z := fun e=>(q:ℂ)*returnPhase γ t e
  have H (e : Internal) : ‖z e‖<1 := by
    unfold z
    rw [norm_mul,norm_real,Real.norm_of_nonneg q0]
    exact (mul_le_of_le_one_right q0 (return_contraction γ t e)).trans_lt q1
  have R := (supported_state_sum z H).mul_left
    (reducedPre γ (fun _=>0) ca cb*reducedBase γ (fun _=>0) A B t)
  apply R.congr
  intro n
  by_cases h : rankAllowed n
  · simp [h,supportTerm,physicalSpinMonomial,faceMonomial,regulated3,z,prod_mul_distrib]
    ring
  · simp [h,supportTerm]

theorem gauss_reduced_abel (q γ : ℝ) (q0 : 0≤q) (q1 : q<1)
    (A B : Boundary) (ca cb : ℕ) :
    HasSum (fun n : Melon.Spins=>damp q n*pairTerm γ (fun _=>0) A B ca cb n)
      (∫t,chartPhysical q γ A B ca cb t ∂V) := by
  have R := reduced_exchange (a:=supportTerm q γ A B ca cb) (f:=chartPhysical q γ A B ca cb)
    (bound:=major q) (env:=fun t=>‖reducedPre γ (fun _=>0) ca cb‖*pairVolume t)
    (support_meas q γ A B ca cb) (support_bound q γ q0 A B ca cb) (major_sum q q0 q1)
    (volume_L1.const_mul _) (support_point q γ q0 q1 A B ca cb)
  simpa only [support_integral] using R

#print axioms gauss_reduced_abel
end
end LQG.SpinFoam.Melon

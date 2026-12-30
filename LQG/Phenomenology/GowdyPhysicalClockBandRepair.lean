import LQG.Phenomenology.GowdyPhysicalClockJacobianRepair
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! Original regular negative-energy Gowdy physical clock on its true
spectral band. Construct the bounded operator by continuous functional
calculus and derive its positive frequency gap and the exact
exponential decay used in the clock Sylvester argument. -/
namespace LQG.Phenomenology.GowdyPhysicalClockBandRepair
open GowdyPhysicalClockJacobianRepair (clock clock_pos)
open Set
open scoped Topology
set_option maxHeartbeats 500000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

noncomputable def bandClock (γ : ℝ) (A : E →L[ℂ] E) : E →L[ℂ] E :=
  cfc (p:=IsSelfAdjoint) (clock γ) A

lemma bandClock_selfadjoint (γ : ℝ) (A : E →L[ℂ] E) :
    IsSelfAdjoint (bandClock γ A) := by
  unfold bandClock
  exact IsSelfAdjoint.cfc

lemma clock_continuous (γ : ℝ) : Continuous (clock γ) := by
  unfold clock
  fun_prop

/-- The actual physical clock has exactly its published quadratic
relation on the entire specified negative constraint-energy band. -/
theorem actual_band_clock_square (γ b : ℝ) (A : E →L[ℂ] E)
    (hγ : 0<γ) (hb : b<0) (hA : IsSelfAdjoint A)
    (hband : ∀ lam ∈ spectrum ℝ A, lam≤b) :
    bandClock γ A ^2 = (-2*γ^2:ℝ) • A := by
  unfold bandClock
  rw [← cfc_pow (clock γ) 2 A (clock_continuous γ).continuousOn hA]
  rw [← cfc_const_mul_id (-2*γ^2:ℝ) A hA]
  apply cfc_congr
  intro lam hlam
  unfold clock
  have hneg : lam<0 := (hband lam hlam).trans_lt hb
  exact Real.sq_sqrt (mul_nonneg_of_nonpos_of_nonpos
    (by nlinarith [sq_pos_of_pos hγ]) hneg.le)

/-- Positive lower bound of every actual physical band frequency,
deduced from the original constraint-energy upper endpoint. -/
theorem actual_band_clock_gap (γ b : ℝ) (A : E →L[ℂ] E)
    (hγ : 0<γ) (hb : b<0) (hA : IsSelfAdjoint A)
    (hband : ∀ lam ∈ spectrum ℝ A, lam≤b) :
    ∀ h∈spectrum ℝ (bandClock γ A), clock γ b≤h := by
  intro h hh
  unfold bandClock at hh
  have he : spectrum ℝ (cfc (p:=IsSelfAdjoint) (clock γ) A) =
      (clock γ) '' spectrum ℝ A :=
    cfc_map_spectrum (R:=ℝ) (p:=IsSelfAdjoint) (f:=clock γ) (a:=A)
      hA (clock_continuous γ).continuousOn
  rw [he] at hh
  obtain ⟨lam,hlam,rfl⟩ := hh
  unfold clock
  apply Real.sqrt_le_sqrt
  nlinarith [mul_le_mul_of_nonneg_left (hband lam hlam) (sq_nonneg γ)]

/-- Exact norm decay for the real physical clock semigroup on its
regular band. No abstract smoothness or exponential decay assumption
replaces the actual spectral square-root operator. -/
theorem actual_band_clock_exp_decay (γ b r : ℝ) (A : E →L[ℂ] E)
    (hγ : 0<γ) (hb : b<0) (hr : 0≤r) (hA : IsSelfAdjoint A)
    (hband : ∀ lam ∈ spectrum ℝ A, lam≤b) :
    ‖NormedSpace.exp ((-r:ℝ) • bandClock γ A)‖ ≤ Real.exp (-r*clock γ b) := by
  have hH := bandClock_selfadjoint γ A
  have hHS : IsSelfAdjoint ((-r:ℝ) • bandClock γ A) :=
    (IsSelfAdjoint.all _).smul hH
  rw [← CFC.real_exp_eq_normedSpace_exp hHS,
    ← cfc_comp_const_mul (-r) Real.exp (bandClock γ A)
      Real.continuous_exp.continuousOn hH]
  apply norm_cfc_le (Real.exp_nonneg _)
  intro s hs
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
  apply Real.exp_le_exp.mpr
  have h := actual_band_clock_gap γ b A hγ hb hA hband s hs
  nlinarith [mul_le_mul_of_nonneg_left h hr]

#print axioms actual_band_clock_square
#print axioms actual_band_clock_gap
#print axioms actual_band_clock_exp_decay
end LQG.Phenomenology.GowdyPhysicalClockBandRepair

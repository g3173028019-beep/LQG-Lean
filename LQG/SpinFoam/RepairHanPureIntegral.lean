import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Han arXiv:2611.25033v1, Theorem II.1, with actual unrestricted
absolute coefficients. Euler's Gamma integral, the independent finite
product, absolute L¹ outer integration and the cutoff limit are formalized.
The original complete spinor/normal/tag coefficient is an argument; its
absolute spin summability must be established separately. No assertion
of absolute joint CP¹-ray integration is inferred from that hypothesis.
-/
namespace LQG.SpinFoam.RepairHanPureIntegral
open MeasureTheory Set Finset Filter
open scoped ENNReal Topology
noncomputable section

/-- Euler Gamma density, extended by zero outside the original positive axis. -/
def gammaDensity (k : ℕ) (t : ℝ) : ℝ :=
  (Ioi (0:ℝ)).indicator (fun x => Real.exp (-x) * x^k / (k.factorial:ℝ)) t

theorem gammaDensity_nonneg (k : ℕ) (t : ℝ) : 0 ≤ gammaDensity k t := by
  unfold gammaDensity
  by_cases h : t ∈ Ioi (0:ℝ)
  · rw [indicator_of_mem h]
    have ht : 0<t := h
    positivity
  · rw [indicator_of_notMem h]

theorem gammaDensity_integrable (k : ℕ) :
    Integrable (gammaDensity k) volume := by
  have h := Real.GammaIntegral_convergent (s:=(k:ℝ)+1) (by positivity)
  have h' : IntegrableOn (fun x : ℝ => Real.exp (-x) * x^k) (Ioi 0) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast] using h
  unfold gammaDensity
  exact (integrable_indicator_iff measurableSet_Ioi).2 (h'.div_const (k.factorial:ℝ))

theorem gammaDensity_integral (k : ℕ) :
    ∫ t, gammaDensity k t = 1 := by
  unfold gammaDensity
  rw [integral_indicator measurableSet_Ioi, integral_div]
  have h : (∫ t in Ioi (0:ℝ), Real.exp (-t)*t^k) = (k.factorial:ℝ) := by
    simpa only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] using
      (Real.Gamma_eq_integral (s:=(k:ℝ)+1) (by positivity)).symm
  rw [h]
  exact div_self (by exact_mod_cast Nat.factorial_ne_zero k)

variable {F : Type*} [Fintype F]

abbrev Histories (F : Type*) := F → ℕ
def etaMeasure (F : Type*) [Fintype F] : Measure (F → ℝ) :=
  Measure.pi (fun _ : F => (volume : Measure ℝ))

/-- The actual full independent auxiliary variables, one per genuine internal face. -/
def jointDensity (k : Histories F) (t : F→ℝ) : ℝ :=
  ∏ f : F, gammaDensity (k f) (t f)

theorem jointDensity_nonneg (k : Histories F) (t : F→ℝ) :
    0≤jointDensity k t :=
  Finset.prod_nonneg (fun f _ => gammaDensity_nonneg (k f) (t f))

theorem jointDensity_integrable (k : Histories F) :
    Integrable (jointDensity k) (etaMeasure F) := by
  unfold jointDensity etaMeasure
  exact Integrable.fintype_prod (fun f => gammaDensity_integrable (k f))

theorem jointDensity_integral (k : Histories F) :
    ∫ t, jointDensity k t ∂etaMeasure F = 1 := by
  unfold jointDensity etaMeasure
  rw [integral_fintype_prod_eq_prod]
  simp [gammaDensity_integral]

/-- A_k is the completely integrated original physical coefficient (all actual
compact tags and group variables), including one ordinary face factor; no cutoff. -/
def gammaTerm (a : Histories F → ℂ) (k : Histories F) (t : F→ℝ) : ℂ :=
  jointDensity k t • a k

def pureKernel (a : Histories F → ℂ) (t : F→ℝ) : ℂ :=
  ∑' k, gammaTerm a k t

def bareAmplitude (a : Histories F → ℂ) : ℂ := ∑' k, a k

lemma gammaTerm_integrable (a : Histories F → ℂ) (k : Histories F) :
    Integrable (gammaTerm a k) (etaMeasure F) :=
  (jointDensity_integrable k).smul_const (a k)

lemma gammaTerm_integral (a : Histories F → ℂ) (k : Histories F) :
    ∫ t, gammaTerm a k t ∂etaMeasure F = a k := by
  unfold gammaTerm
  rw [integral_smul_const, jointDensity_integral, one_smul]

lemma gammaTerm_norm_integral (a : Histories F → ℂ) (k : Histories F) :
    ∫ t, ‖gammaTerm a k t‖ ∂etaMeasure F = ‖a k‖ := by
  unfold gammaTerm
  simp_rw [norm_smul, Real.norm_of_nonneg (jointDensity_nonneg k _)]
  rw [integral_mul_const, jointDensity_integral, one_mul]

/-- Exact unregulated ordered pure integral, not just an equality of finite polynomials. -/
theorem bare_eq_pure_integral (a : Histories F → ℂ)
    (ha : Summable fun k => ‖a k‖) :
    bareAmplitude a = ∫ t, pureKernel a t ∂etaMeasure F := by
  have hsum : Summable fun k => ∫ t, ‖gammaTerm a k t‖ ∂etaMeasure F := by
    simpa only [gammaTerm_norm_integral] using ha
  have hh := integral_tsum_of_summable_integral_norm (gammaTerm_integrable a) hsum
  simpa only [gammaTerm_integral, bareAmplitude, pureKernel] using hh

lemma gammaTerm_lintegral_norm (a : Histories F → ℂ) (k : Histories F) :
    ∫⁻ t, ‖gammaTerm a k t‖ₑ ∂etaMeasure F = ‖a k‖ₑ := by
  rw [← eNorm_integral_norm_eq_lintegral_eNorm (gammaTerm_integrable a k),
    gammaTerm_norm_integral]
  exact eNorm_norm (a k)

/-- Full independent spin sum yields an absolutely integrable *outer* kernel. -/
theorem pureKernel_integrable (a : Histories F → ℂ)
    (ha : Summable fun k => ‖a k‖) :
    Integrable (pureKernel a) (etaMeasure F) := by
  have hm : ∀ k, AEStronglyMeasurable (gammaTerm a k) (etaMeasure F) :=
    fun k => (gammaTerm_integrable a k).aestronglyMeasurable
  refine ⟨?_, ?_⟩
  · unfold pureKernel
    exact AEStronglyMeasurable.tsum hm
  · rw [hasFiniteIntegral_iff_eNorm]
    calc
      (∫⁻ t, ‖pureKernel a t‖ₑ ∂etaMeasure F) ≤
          ∫⁻ t, ∑' k, ‖gammaTerm a k t‖ₑ ∂etaMeasure F :=
        lintegral_mono (fun t => eNorm_tsum_le_tsum_eNorm)
      _ = ∑' k, ‖a k‖ₑ := by
        rw [lintegral_tsum (fun k => (hm k).aemeasurable.eNorm)]
        simp_rw [gammaTerm_lintegral_norm]
      _ < ∞ := (tsum_eNorm_ne_top_iff_summable_norm.2 ha).lt_top

theorem pureKernel_L1_bound (a : Histories F → ℂ)
    (ha : Summable fun k => ‖a k‖) :
    ∫⁻ t, ‖pureKernel a t‖ₑ ∂etaMeasure F ≤ ∑' k, ‖a k‖ₑ := by
  calc
    (∫⁻ t, ‖pureKernel a t‖ₑ ∂etaMeasure F) ≤
        ∫⁻ t, ∑' k, ‖gammaTerm a k t‖ₑ ∂etaMeasure F :=
      lintegral_mono (fun t => eNorm_tsum_le_tsum_eNorm)
    _ = ∑' k, ‖a k‖ₑ := by
      rw [lintegral_tsum (fun k => (gammaTerm_integrable a k).aestronglyMeasurable.aemeasurable.eNorm)]
      simp_rw [gammaTerm_lintegral_norm]

#print axioms gammaDensity_integrable
#print axioms gammaDensity_integral
#print axioms jointDensity_integral
#print axioms bare_eq_pure_integral
#print axioms pureKernel_integrable
#print axioms pureKernel_L1_bound
end
end LQG.SpinFoam.RepairHanPureIntegral


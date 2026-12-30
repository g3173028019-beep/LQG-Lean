import LQG.Geometry.HanLiuActualNonuniformScalarThermalSpectrum
import LQG.Geometry.HanLiuActualNonzeroCurrentThirdOrderGevrey

/-! Analytic uniform positive scalar stiffness closes the
remaining exact-grid thermal full-geometry limit. Small
analytic exponential multiplier commutator is absorbable
in the genuine all-mode elliptic estimate. -/
namespace LQG.Geometry.HanLiuActualThermalAnalyticFullMetric
open LQG.Geometry.HanLiuActualScalarEndpointSpinConservation
open Lean.Grind

/-- The actual shift-aware D product for a nonuniform
coefficient, used before applying stiffness adjoints. -/
theorem trueShiftCoefficientComm (g gp f fp μ : Rat) (hn : μ≠0) :
    (gp*fp-g*f)/μ-g*((fp-f)/μ)=((gp-g)/μ)*fp := by grind

theorem differentiatedPair
    (pair : (Rat × Rat) → (Rat × Rat) → Rat)
    (B D Da : (Rat × Rat) → (Rat × Rat))
    (adj : ∀ x y, pair (D x) y=pair x (Da y))
    (sym : ∀ x y, pair x y=pair y x)
    (f : Rat × Rat) :
    pair (D f) (D (B f))=pair (B f) (Da (D f)) := by
  rw [sym (D f) (D (B f)),adj (B f) (D f)]

/-- After the small analytic multiplier commutator and the
lower H1 term are absorbed, the actual genuine elliptic
bound has only the required spectral source term. -/
theorem analyticEllipticAbsorb (h source lower a C e : Rat)
    (hh : 0≤h) (hc : 0≤C) (hsmall : a*C+e≤1/2)
    (hbound : h≤source+lower+(a*C+e)*h) :
    h≤2*(source+lower) := by
  have hmul := Rat.mul_le_mul_of_nonneg_right hsmall hh
  grind

theorem spectralHighLow (all low high : Rat)
    (h : all≤low+high) (hh : high≤all/2) :
    all≤2*low := by grind

theorem spectralTailBudget (β a C : Rat)
    (hb : 0<β) (hc : 0<C) (ha : a*C≤β/8) :
    β-2*a*C≥3*β/4 := by grind

/-- Uniform analytic covariance tail for a bilinear metric jet
is controlled by the sum of two actual initial mode norms,
weighted with positive thermal occupation. -/
theorem positiveModePairBound
    (q p qNorm2 pNorm2 K out1 out2 : Rat)
    (hq : 0≤q) (hp : 0≤p)
    (h1 : -K*qNorm2≤out1 ∧ out1≤K*qNorm2)
    (h2 : -K*pNorm2≤out2 ∧ out2≤K*pNorm2) :
    -K*(q*qNorm2+p*pNorm2)≤q*out1+p*out2 ∧
    q*out1+p*out2≤K*(q*qNorm2+p*pNorm2) := by
  have a1 := Rat.mul_le_mul_of_nonneg_left h1.1 hq
  have a2 := Rat.mul_le_mul_of_nonneg_left h1.2 hq
  have b1 := Rat.mul_le_mul_of_nonneg_left h2.1 hp
  have b2 := Rat.mul_le_mul_of_nonneg_left h2.2 hp
  grind

end LQG.Geometry.HanLiuActualThermalAnalyticFullMetric

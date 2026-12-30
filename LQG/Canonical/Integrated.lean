import LQG.Canonical.GaussHamiltonian
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # From differential identities to smeared canonical forms on ℝ³
In contrast to assuming a zero surface integral, we prove the integral of a divergence
vanishes on the entire chart, for a C¹-along-coordinate current with integrable components
and integrable coordinate derivatives. These falloff conditions exclude edge sectors and
arbitrary nonzero boundary charges. The measure can be any additive Haar measure. -/
namespace LQG.Canonical
open Matrix MeasureTheory Measure
noncomputable section

def DecayingCurrent (μ : Measure V3) (J : Shift) : Prop :=
  ∀ a, Integrable (J a) μ ∧ Integrable (fun x => scalarD (J a) x a) μ ∧
    ∀ x, DifferentiableAt ℝ (fun t => J a (coordLine x a t)) 0

def divCurrent (J : Shift) (x : V3) : ℝ := ∑ a, scalarD (J a) x a

theorem divCurrent_integrable {μ : Measure V3} {J : Shift} (h : DecayingCurrent μ J) :
    Integrable (divCurrent J) μ :=
  integrable_finsetSum _ (fun a _ => (h a).2.1)

theorem integral_divCurrent_zero (μ : Measure V3) [IsAddHaarMeasure μ] (J : Shift)
    (h : DecayingCurrent μ J) : ∫ x, divCurrent J x ∂μ = 0 := by
  have hD (a : Coord) : ∫ x, scalarD (J a) x a ∂μ = 0 := by
    have hh := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (μ := μ) (v := Pi.single a (1:ℝ)) (B := ContinuousLinearMap.mul ℝ ℝ)
      (f := fun _ : V3 => (1:ℝ)) (f' := fun _ => (0:ℝ)) (g := J a)
      (g' := fun x => scalarD (J a) x a) (by simp) (by simpa using (h a).2.1)
      (by simpa using (h a).1)
      (fun _ _ => hasDerivAt_const (0:ℝ) (1:ℝ)) (fun x _ => ((h a).2.2 x).hasDerivAt)
    simpa using hh
  simp only [divCurrent]
  rw [integral_finsetSum _ (fun a _ => (h a).2.1)]
  simp [hD]

def spinBC (e v : Form1) : Shift := ![boundaryCurrent e v 1 2, boundaryCurrent e v 2 0,
  boundaryCurrent e v 0 1]

theorem spinBC_div (e v : Form1) (x : V3) :
    boundaryDivergence e v x = divCurrent (spinBC e v) x := by
  simp only [divCurrent, Fin.sum_univ_three]; rfl

/-- The integrated Ashtekar–Barbero canonical one-form equals the extrinsic-curvature
one-form under checkable falloff hypotheses (here, on a single ℝ³ chart). -/
theorem integrated_barbero_potential (μ : Measure V3) [IsAddHaarMeasure μ] (Γ e v B dK : Form1)
    (κ γ : ℝ) (hκ : κ ≠ 0) (hγ : γ ≠ 0) (he : ∀ x, ChartRegular e x)
    (hv : ∀ x, ChartRegular v x) (ht : ∀ x a b, covCurl Γ e x a b = 0)
    (hl : ∀ x, linearizedCartan Γ e v (fun a => B a x) x)
    (hJ : DecayingCurrent μ (spinBC e v))
    (hK : Integrable (fun x => potentialPair (fun a => triadFlux e a x) (fun a => dK a x) / κ) μ) :
    (∫ x, potentialPair (fun a => triadFlux e a x) (fun a => B a x + γ • dK a x) / (κ*γ) ∂μ) =
      ∫ x, potentialPair (fun a => triadFlux e a x) (fun a => dK a x) / κ ∂μ := by
  have hx (x : V3) := barbero_potential_density Γ e v (fun a => B a x) (fun a => dK a x) x κ γ
    hκ hγ (he x) (hv x) (ht x) (hl x)
  simp_rw [hx, spinBC_div]
  rw [integral_add hK ((divCurrent_integrable hJ).div_const _), integral_div (2*κ*γ) (divCurrent (spinBC e v)),
    integral_divCurrent_zero μ _ hJ, zero_div, add_zero]

def gaugeBC (α : Field) (U : Form1) : Shift := fun a x => α x ⬝ᵥ U a x

/-- The smeared Gauss first variation pairs with the true canonical two-form, with the
rotation and the inhomogeneous connection variation both retained. -/
theorem integrated_gauss_moment (μ : Measure V3) [IsAddHaarMeasure μ] (A E B U : Form1)
    (α : Field) (hα : ∀ x a, RegularIn α x a) (hU : ∀ x, ChartRegular U x)
    (hJ : DecayingCurrent μ (gaugeBC α U))
    (hW : Integrable (fun x => cotangentTwoForm (fun a => gaugeA A α a x) (fun a => gaugeE E α a x)
       (fun a => B a x) (fun a => U a x)) μ) :
    (∫ x, α x ⬝ᵥ gaussLin A E B U x ∂μ) =
    ∫ x, cotangentTwoForm (fun a => gaugeA A α a x) (fun a => gaugeE E α a x)
      (fun a => B a x) (fun a => U a x) ∂μ := by
  have hloc (x : V3) : α x ⬝ᵥ gaussLin A E B U x =
      cotangentTwoForm (fun a => gaugeA A α a x) (fun a => gaugeE E α a x)
        (fun a => B a x) (fun a => U a x) + divCurrent (gaugeBC α U) x :=
    gauss_moment_density A E B U α x (hα x) (hU x)
  simp_rw [hloc]
  rw [integral_add hW (divCurrent_integrable hJ), integral_divCurrent_zero μ _ hJ, add_zero]

#print axioms integral_divCurrent_zero
#print axioms integrated_barbero_potential
#print axioms integrated_gauss_moment
end
end LQG.Canonical

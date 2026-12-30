import LQG.Geometry.SignedReggeDistribution
import LQG.Geometry.HLLMetricMollification

/-! The actual summed-stratum estimate of paper 28, with the original
codimension-dependent trace scaling. This establishes the real integration
and summation step; standard simplex Sobolev trace estimates supply the
two displayed trace/area premises, not the claimed Einstein residual. -/
namespace LQG.Geometry.SignedReggeDistribution
open MeasureTheory Set Finset
noncomputable section

theorem young_test (a N : ℝ) (hN : 0<N) :
    |a|≤a^2/(2*N)+N/2 := by
  have hs : |a| * (2*N)≤a^2+N^2 := by
    nlinarith [sq_nonneg (|a|-N),sq_abs a]
  calc
    _ ≤ (a^2+N^2)/(2*N) := (le_div_iff₀ (by positivity)).2 hs
    _ = _ := by field_simp [hN.ne'] <;> ring

variable {X : Type} [MeasurableSpace X]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The true stratum integrals, evaluated with their auxiliary real
positive measure in paper 28's Taylor-remainder bound. The density
coefficients are included in r, not in the auxiliary chart measure. -/
def stratumSum (μ : ι→Measure X) (r : ι→X→ℝ) : ℝ :=
  ∑ i, ∫ y, r i y ∂μ i

theorem stratum_remainder_real (μ : ι→Measure X) (r f : ι→X→ℝ)
    (h C A N : ℝ) (codim : ℕ) (hh : 0<h) (hC : 0≤C) (hA : 0≤A) (hN : 0<N)
    (hμ : ∀ i, (μ i) univ≠⊤)
    (hr : ∀ i, Integrable (r i) (μ i))
    (hf : ∀ i, Integrable (f i) (μ i))
    (hf2 : ∀ i, Integrable (fun y => (f i y)^2) (μ i))
    (hpoint : ∀ i y, |r i y|≤C*h^(codim+2)*|f i y|)
    (harea : (∑ i, (μ i).real univ)≤A*(h⁻¹)^codim)
    (htrace : (∑ i, ∫ y, (f i y)^2 ∂μ i)≤A*(h⁻¹)^codim*N^2) :
    |stratumSum μ r|≤C*A*h^2*N := by
  have hOne (i:ι) : |∫ y, r i y ∂μ i|≤
      C*h^(codim+2)*(∫ y, |f i y| ∂μ i) := by
    calc
      _ ≤ ∫ y, |r i y| ∂μ i := by simpa only [←Real.norm_eq_abs] using norm_integral_le_integral_norm (r i)
      _ ≤ ∫ y, C*h^(codim+2)*|f i y| ∂μ i :=
        integral_mono (hr i).abs ((hf i).abs.const_mul _) (hpoint i)
      _ = _ := integral_const_mul _ _
  have hYoung (i : ι) : (∫ y, |f i y| ∂μ i) ≤
      (∫ y, (f i y)^2 ∂μ i)/(2*N)+(μ i).real univ*(N/2) := by
    letI : IsFiniteMeasure (μ i) := ⟨lt_top_iff_ne_top.mpr (hμ i)⟩
    have h := integral_mono (hf i).abs (((hf2 i).div_const (2*N)).add (integrable_const (N/2)))
      (fun y=>young_test (f i y) N hN)
    simp only [Pi.add_apply] at h
    rw [integral_add ((hf2 i).div_const (2*N)) (integrable_const (N/2)),
      integral_div,integral_const,smul_eq_mul] at h
    exact h
  have hY : (∑ i,∫ y,|f i y| ∂μ i)≤A*(h⁻¹)^codim*N := by
    calc
      _ ≤ ∑ i, ((∫ y, (f i y)^2 ∂μ i)/(2*N)+(μ i).real univ*(N/2)) :=
        sum_le_sum (fun i _ => hYoung i)
      _ = (∑ i,∫ y, (f i y)^2 ∂μ i)/(2*N)+(∑ i,(μ i).real univ)*(N/2) := by
        rw [sum_add_distrib,sum_div,sum_mul]
      _ ≤ (A*(h⁻¹)^codim*N^2)/(2*N)+A*(h⁻¹)^codim*(N/2) :=
        add_le_add (div_le_div_of_nonneg_right htrace (by positivity))
          (mul_le_mul_of_nonneg_right harea (by positivity))
      _ = _ := by field_simp [hN.ne'] <;> ring
  unfold stratumSum
  calc
    _ ≤ ∑ i, |∫ y,r i y ∂μ i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,C*h^(codim+2)*(∫ y, |f i y| ∂μ i) := sum_le_sum (fun i _=>hOne i)
    _ = C*h^(codim+2)*(∑ i,∫ y, |f i y| ∂μ i) := by rw [mul_sum]
    _ ≤ C*h^(codim+2)*(A*(h⁻¹)^codim*N) := mul_le_mul_of_nonneg_left hY (by positivity)
    _ = _ := by
      rw [pow_add]
      calc
        _ = C*A*((h*h⁻¹)^codim)*h^2*N := by rw [mul_pow]; ring
        _ = _ := by rw [mul_inv_cancel₀ hh.ne',one_pow,mul_one]

/-- Three strata use exactly the original powers: bulk h², face h³,
hinge h⁴ against auxiliary measures scaling like 1,h⁻¹,h⁻².
No leading face or hinge terms are estimated separately: the linear
mixed-variation contribution must be disposed of by the action Hessian. -/
theorem combine_signed_remainder (B F H L h N Cb Cf Ch Cl : ℝ)
    (hB : |B|≤Cb*h^2*N) (hF : |F|≤Cf*h^2*N)
    (hH : |H|≤Ch*h^2*N) (hL : |L|≤Cl*h^2*N) :
    |L+B+F+H|≤(Cl+Cb+Cf+Ch)*h^2*N := by
  linarith [abs_add_le L B,abs_add_le (L+B) F,abs_add_le (L+B+F) H]

#print axioms stratum_remainder_real
#print axioms combine_signed_remainder
end
end LQG.Geometry.SignedReggeDistribution

import LQG.Continuum.Weyl
import Mathlib
/- Copyright 2026 The Lightlike contributors. Licensed under Apache-2.0; see
LQG/Continuum/Lightlike-LICENSE.txt. Adapted from WeylIntegrationSU2.lean,
commit 0c175f53243fd23cbe8549394c2bfb45fe0f1913, git blob
9850ac500a6b389ace0c797f32faa37a83e75210, upstream Lean 4.35.
The polynomial-density proof below is reused; its interfacing with the
actual project SU2 Haar character moments is established separately. -/
noncomputable section
open MeasureTheory Matrix Polynomial
namespace LQG.Continuum.ClassMeasure
theorem span_chebyshevU_eq_top :
    Submodule.span ℝ (Set.range fun n : ℕ => Chebyshev.U ℝ (n : ℤ)) = ⊤ := by
  have hU : ∀ n : ℕ, Chebyshev.U ℝ (n : ℤ) ∈
      Submodule.span ℝ (Set.range fun n : ℕ => Chebyshev.U ℝ (n : ℤ)) :=
    fun n => Submodule.subset_span ⟨n, rfl⟩
  have hUm : ∀ n : ℕ, Chebyshev.U ℝ ((n : ℤ) - 1) ∈
      Submodule.span ℝ (Set.range fun n : ℕ => Chebyshev.U ℝ (n : ℤ)) := by
    intro n
    cases n with
    | zero => simp [Chebyshev.U_neg_one]
    | succ k =>
      have h : (((k + 1 : ℕ) : ℤ)) - 1 = (k : ℤ) := by push_cast; ring
      rw [h]
      exact hU k
  have hX : ∀ q ∈ Submodule.span ℝ (Set.range fun n : ℕ => Chebyshev.U ℝ (n : ℤ)),
      (X : ℝ[X]) * q ∈ Submodule.span ℝ (Set.range fun n : ℕ => Chebyshev.U ℝ (n : ℤ)) := by
    intro q hq
    refine Submodule.span_induction (p := fun q _ => (X : ℝ[X]) * q ∈
      Submodule.span ℝ (Set.range fun n : ℕ => Chebyshev.U ℝ (n : ℤ))) ?_ ?_ ?_ ?_ hq
    · rintro _ ⟨n, rfl⟩
      have h2 : (2 : ℝ) • ((X : ℝ[X]) * Chebyshev.U ℝ (n : ℤ)) =
          Chebyshev.U ℝ ((n : ℤ) + 1) + Chebyshev.U ℝ ((n : ℤ) - 1) := by
        rw [Chebyshev.U_add_one ℝ (n : ℤ), sub_add_cancel, two_smul, two_mul, add_mul]
      have key : (X : ℝ[X]) * Chebyshev.U ℝ (n : ℤ) =
          (2 : ℝ)⁻¹ • (Chebyshev.U ℝ ((n : ℤ) + 1) + Chebyshev.U ℝ ((n : ℤ) - 1)) := by
        rw [← h2, inv_smul_smul₀ two_ne_zero]
      have h1 : Chebyshev.U ℝ ((n : ℤ) + 1) ∈
          Submodule.span ℝ (Set.range fun n : ℕ => Chebyshev.U ℝ (n : ℤ)) := by
        have h : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [h]
        exact hU (n + 1)
      show (X : ℝ[X]) * Chebyshev.U ℝ (n : ℤ) ∈ _
      rw [key]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _ h1 (hUm n))
    · simp
    · intro x y _ _ hx hy
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
    · intro c x _ hx
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ _ hx
  have hpow : ∀ n : ℕ, (X : ℝ[X]) ^ n ∈
      Submodule.span ℝ (Set.range fun n : ℕ => Chebyshev.U ℝ (n : ℤ)) := by
    intro n
    induction n with
    | zero =>
      have h := hU 0
      simpa [Chebyshev.U_zero] using h
    | succ k ih =>
      rw [pow_succ']
      exact hX _ ih
  rw [eq_top_iff]
  rintro p -
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact Submodule.add_mem _ hp hq
  | monomial n a =>
    rw [← Polynomial.smul_X_eq_monomial]
    exact Submodule.smul_mem _ _ (hpow n)

/-! ### The two sides on polynomials -/

lemma integral_cos_nat_mul (m : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, Real.cos ((m : ℝ) * θ) = if m = 0 then 2 * Real.pi else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [if_neg hm]
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    have hs : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi _
    rw [intervalIntegral.integral_comp_mul_left (fun x => Real.cos x) hm', integral_cos]
    simp [hs]

/-- The right side of the Weyl integration formula on `U_n`. -/
theorem integral_U_cos_mul_sin_sq (n : ℕ) :
    ∫ θ in (0 : ℝ)..2 * Real.pi, (Chebyshev.U ℝ n).eval (Real.cos θ) * Real.sin θ ^ 2 =
      if n = 0 then Real.pi else 0 := by
  have h1 : ∀ θ : ℝ, (Chebyshev.U ℝ n).eval (Real.cos θ) * Real.sin θ ^ 2 =
      (Real.cos ((n : ℝ) * θ) - Real.cos (((n + 2 : ℕ) : ℝ) * θ)) / 2 := by
    intro θ
    have e1 : ((n : ℝ) * θ + ((n + 2 : ℕ) : ℝ) * θ) / 2 = ((n : ℝ) + 1) * θ := by push_cast; ring
    have e2 : ((n : ℝ) * θ - ((n + 2 : ℕ) : ℝ) * θ) / 2 = -θ := by push_cast; ring
    rw [pow_two, ← mul_assoc, Chebyshev.U_real_cos, Real.cos_sub_cos, e1, e2, Real.sin_neg,
      Int.cast_natCast]
    ring
  simp_rw [h1]
  have hi1 : IntervalIntegrable (fun θ : ℝ => Real.cos ((n : ℝ) * θ)) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ => Real.cos ((n : ℝ) * θ)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => Real.cos (((n + 2 : ℕ) : ℝ) * θ)) volume 0
      (2 * Real.pi) :=
    (by fun_prop : Continuous fun θ : ℝ => Real.cos (((n + 2 : ℕ) : ℝ) * θ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2,
    integral_cos_nat_mul, integral_cos_nat_mul]
  by_cases hn : n = 0
  · subst hn
    simp
  · simp [hn]

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable (su2HalfTr : X → ℝ) (continuous_su2HalfTr : Continuous su2HalfTr)
variable (su2HalfTr_mem_Icc : ∀ g, su2HalfTr g ∈ Set.Icc (-1:ℝ) 1)
variable (integral_U_halfTr : ∀ n : ℕ, 
    ∫ g, (Chebyshev.U ℝ n).eval (su2HalfTr g) ∂μ = if n=0 then 1 else 0)

include continuous_su2HalfTr integral_U_halfTr in
theorem integral_eval_su2HalfTr (p : ℝ[X]) :
    ∫ g, p.eval (su2HalfTr g) ∂μ =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi, p.eval (Real.cos θ) * Real.sin θ ^ 2 := by
  have hspan : p ∈ Submodule.span ℝ (Set.range fun n : ℕ => Chebyshev.U ℝ (n : ℤ)) := by
    rw [span_chebyshevU_eq_top]
    exact Submodule.mem_top
  have hint : ∀ q : ℝ[X], Integrable (fun g => q.eval (su2HalfTr g)) μ := fun q =>
    ((Polynomial.continuous q).comp continuous_su2HalfTr).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hii : ∀ q : ℝ[X], IntervalIntegrable (fun θ => q.eval (Real.cos θ) * Real.sin θ ^ 2) volume 0
      (2 * Real.pi) := fun q =>
    (((Polynomial.continuous q).comp Real.continuous_cos).mul
      (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  refine Submodule.span_induction (p := fun q _ => ∫ g, q.eval (su2HalfTr g) ∂μ =
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi, q.eval (Real.cos θ) * Real.sin θ ^ 2) ?_ ?_ ?_ ?_ hspan
  · rintro _ ⟨n, rfl⟩
    show ∫ g, (Chebyshev.U ℝ n).eval (su2HalfTr g) ∂μ = (1 / Real.pi) *
      ∫ θ in (0 : ℝ)..2 * Real.pi, (Chebyshev.U ℝ n).eval (Real.cos θ) * Real.sin θ ^ 2
    rw [integral_U_halfTr, integral_U_cos_mul_sin_sq]
    split_ifs <;> simp [Real.pi_ne_zero]
  · simp
  · intro q r _ _ hq hr
    simp only [Polynomial.eval_add, add_mul]
    rw [integral_add (hint q) (hint r), intervalIntegral.integral_add (hii q) (hii r), hq, hr]
    ring
  · intro c q _ hq
    simp only [Polynomial.eval_smul, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, intervalIntegral.integral_const_mul, hq]
    ring

/-! ### The Weyl integration formula -/

include continuous_su2HalfTr su2HalfTr_mem_Icc integral_U_halfTr in
/-- The normalized angular integral law for arbitrary continuous real tests. -/
theorem integral_comp_su2HalfTr (G : ℝ → ℝ) (hG : Continuous G) :
    ∫ g, G (su2HalfTr g) ∂μ =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi, G (Real.cos θ) * Real.sin θ ^ 2 := by
  refine eq_of_abs_sub_le_all fun ε hε => ?_
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 G hG.continuousOn (ε / 3)
    (by positivity)
  have hLp := integral_eval_su2HalfTr μ su2HalfTr continuous_su2HalfTr integral_U_halfTr p
  have hpt : ∀ g : X, |p.eval (su2HalfTr g) - G (su2HalfTr g)| ≤ ε / 3 := fun g =>
    (hp _ (su2HalfTr_mem_Icc g)).le
  have hptθ : ∀ θ : ℝ, |p.eval (Real.cos θ) - G (Real.cos θ)| ≤ ε / 3 := fun θ =>
    (hp _ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩).le
  have hG1 : Integrable (fun g => G (su2HalfTr g)) μ :=
    (hG.comp continuous_su2HalfTr).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp1 : Integrable (fun g => p.eval (su2HalfTr g)) μ :=
    ((Polynomial.continuous p).comp continuous_su2HalfTr).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hL : |∫ g, G (su2HalfTr g) ∂μ - ∫ g, p.eval (su2HalfTr g) ∂μ| ≤ ε / 3 := by
    rw [← integral_sub hG1 hp1]
    have h := norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun g => G (su2HalfTr g) - p.eval (su2HalfTr g)) (C := ε / 3)
      (Filter.Eventually.of_forall fun g => by
        rw [Real.norm_eq_abs, abs_sub_comm]
        exact hpt g)
    simpa using h
  have hG2 : IntervalIntegrable (fun θ => G (Real.cos θ) * Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
    ((hG.comp Real.continuous_cos).mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have hp2 : IntervalIntegrable (fun θ => p.eval (Real.cos θ) * Real.sin θ ^ 2) volume 0
      (2 * Real.pi) :=
    (((Polynomial.continuous p).comp Real.continuous_cos).mul
      (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have hR : |(1 / Real.pi) * (∫ θ in (0 : ℝ)..2 * Real.pi, G (Real.cos θ) * Real.sin θ ^ 2) -
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi, p.eval (Real.cos θ) * Real.sin θ ^ 2| ≤
      2 * (ε / 3) := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hG2 hp2, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
      (f := fun θ => G (Real.cos θ) * Real.sin θ ^ 2 - p.eval (Real.cos θ) * Real.sin θ ^ 2)
      (C := ε / 3) (fun θ _ => by
        rw [← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm]
        have h1 := hptθ θ
        have h2 : |Real.sin θ ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (sq_nonneg _)]
          exact Real.sin_sq_le_one θ
        calc |p.eval (Real.cos θ) - G (Real.cos θ)| * |Real.sin θ ^ 2| ≤ ε / 3 * 1 :=
              mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
          _ = ε / 3 := mul_one _)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
    have h3 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
    refine h3.trans (le_of_eq ?_)
    field_simp
  have hsplit : ∫ g, G (su2HalfTr g) ∂μ -
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi, G (Real.cos θ) * Real.sin θ ^ 2 =
      (∫ g, G (su2HalfTr g) ∂μ - ∫ g, p.eval (su2HalfTr g) ∂μ) -
      ((1 / Real.pi) * (∫ θ in (0 : ℝ)..2 * Real.pi, G (Real.cos θ) * Real.sin θ ^ 2) -
        (1 / Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi, p.eval (Real.cos θ) * Real.sin θ ^ 2) := by
    rw [hLp]
    ring
  rw [hsplit]
  calc |_ - _| ≤ |∫ g, G (su2HalfTr g) ∂μ - ∫ g, p.eval (su2HalfTr g) ∂μ| +
        |(1 / Real.pi) * (∫ θ in (0 : ℝ)..2 * Real.pi, G (Real.cos θ) * Real.sin θ ^ 2) -
          (1 / Real.pi) * ∫ θ in (0 : ℝ)..2 * Real.pi, p.eval (Real.cos θ) * Real.sin θ ^ 2| :=
        abs_sub _ _
    _ ≤ ε / 3 + 2 * (ε / 3) := add_le_add hL hR
    _ = ε := by ring

#print axioms integral_eval_su2HalfTr
#print axioms integral_comp_su2HalfTr
end LQG.Continuum.ClassMeasure

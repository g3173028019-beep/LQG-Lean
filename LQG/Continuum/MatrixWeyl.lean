import LQG.Continuum.MatrixConjugacy
import LQG.Continuum.ClassMeasure
import LQG.Kinematics.VertexMultiplicity
/- Copyright 2026 The Lightlike contributors; Apache-2.0, see Lightlike-LICENSE.txt.
Port of character-to-Chebyshev arguments of WeylIntegrationSU2.lean at
0c175f53243fd23cbe8549394c2bfb45fe0f1913 (blob 9850ac500a6b389ace0c797f32faa37a83e75210).
Use native finite-graph characters and their actual probability Haar mean, not
an abstract Peter-Weyl assumption. -/
noncomputable section
namespace LQG.Continuum.MatrixClass
open Matrix MeasureTheory Polynomial LQG.Kinematics.Graph
theorem character_continuous (n:ℕ) : Continuous (Spin.character n) := by
  show Continuous fun g => ∑ i, Spin.D n g i i
  exact continuous_finsetSum _ fun i _ => (Spin.Dc n).matrix_elem i i

/-- The character of the spin-`n/2` representation on the torus: the sum of the weights. -/
lemma su2Spin_character_torusExp (n : ℕ) (θ : ℝ) :
    Spin.character n (torusExp θ) =
      ∑ k : Fin (n + 1), Complex.exp ((((n : ℝ) - 2 * (k : ℕ)) * θ : ℝ) * Complex.I) := by
  have h : Spin.D n (torusExp θ) = diagonal fun k : Fin (n + 1) =>
      Complex.exp ((((n : ℝ) - 2 * (k : ℕ)) * θ : ℝ) * Complex.I) := Lightlike.SU2.spinMat_torus_exp θ
  show (Spin.D n (torusExp θ)).trace = _
  rw [h, Matrix.trace_diagonal]

/-- **The character formula for SU(2)**: `χ_n(diag(e^{iθ}, e^{-iθ})) · sin θ = sin((n+1)θ)`. -/
theorem su2Spin_character_torusExp_mul_sin (n : ℕ) (θ : ℝ) :
    Spin.character n (torusExp θ) * Complex.sin θ =
      Complex.sin ((((n : ℝ) + 1) * θ : ℝ)) := by
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℂ,
      ∀ j : ℕ, F j = Complex.exp ((((n : ℝ) + 1 - 2 * (j : ℕ)) * θ : ℝ) * Complex.I) :=
    ⟨_, fun _ => rfl⟩
  have hterm : ∀ k : ℕ, Complex.exp ((((n : ℝ) - 2 * (k : ℕ)) * θ : ℝ) * Complex.I) * Complex.sin θ =
      (F (k + 1) - F k) * Complex.I / 2 := by
    intro k
    have h1 : Complex.exp ((((n : ℝ) - 2 * (k : ℕ)) * θ : ℝ) * Complex.I) *
        Complex.exp (-(θ : ℂ) * Complex.I) = F (k + 1) := by
      rw [hF, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have h2 : Complex.exp ((((n : ℝ) - 2 * (k : ℕ)) * θ : ℝ) * Complex.I) *
        Complex.exp ((θ : ℂ) * Complex.I) = F k := by
      rw [hF, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [← h1, ← h2, Complex.sin]
    ring
  rw [su2Spin_character_torusExp, Finset.sum_mul]
  simp_rw [hterm]
  rw [← Finset.sum_div, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun k => F (k + 1) - F k) (n + 1),
    Finset.sum_range_sub]
  have e1 : F (n + 1) = Complex.exp (-((((n : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hF]
    congr 1
    push_cast
    ring
  have e2 : F 0 = Complex.exp (((((n : ℝ) + 1) * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hF]
    congr 1
    push_cast
    ring
  rw [e1, e2, Complex.sin]

/-- The set where `sin` does not vanish is dense. -/
lemma dense_sin_ne_zero : Dense {θ : ℝ | Real.sin θ ≠ 0} := by
  have hc : {θ : ℝ | Real.sin θ = 0}.Countable := by
    have h : {θ : ℝ | Real.sin θ = 0} = Set.range fun k : ℤ => (k : ℝ) * Real.pi := by
      ext θ
      simp [Real.sin_eq_zero_iff]
    rw [h]
    exact Set.countable_range _
  exact hc.dense_compl ℝ

/-- On the torus the character of the spin-`n/2` representation is `U_n(cos θ)`. -/
theorem su2Spin_character_torusExp_eq_U (n : ℕ) (θ : ℝ) :
    Spin.character n (torusExp θ) = (((Chebyshev.U ℝ n).eval (Real.cos θ) : ℝ) : ℂ) := by
  have hc1 : Continuous fun θ : ℝ => Spin.character n (torusExp θ) :=
    (character_continuous n).comp continuous_torusExp
  have hc2 : Continuous fun θ : ℝ => (((Chebyshev.U ℝ n).eval (Real.cos θ) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((Polynomial.continuous _).comp Real.continuous_cos)
  have hpt : ∀ θ ∈ {θ : ℝ | Real.sin θ ≠ 0},
      Spin.character n (torusExp θ) = (((Chebyshev.U ℝ n).eval (Real.cos θ) : ℝ) : ℂ) := by
    intro θ hθ
    have hs : Complex.sin (θ : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sin]
      exact_mod_cast hθ
    apply mul_right_cancel₀ hs
    rw [su2Spin_character_torusExp_mul_sin, ← Complex.ofReal_sin θ, ← Complex.ofReal_mul,
      Chebyshev.U_real_cos, Complex.ofReal_sin]
    simp
  exact congrFun (Continuous.ext_on dense_sin_ne_zero hc1 hc2 hpt) θ

/-- **The character of the spin-`n/2` representation is `U_n` of the half-trace.** -/
theorem su2Spin_character_eq_U (n : ℕ) (g : SU2) :
    Spin.character n g = (((Chebyshev.U ℝ n).eval (su2HalfTr g) : ℝ) : ℂ) := by
  obtain ⟨h, θ, -, -, rfl⟩ := exists_conj_torusExp_Icc g
  rw [Spin.character_conjugate, su2HalfTr_conj, su2HalfTr_torusExp, su2Spin_character_torusExp_eq_U]


theorem canonical_U_moment (n:ℕ) :
    ∫ g, (Chebyshev.U ℝ n).eval (su2HalfTr g) ∂H = if n=0 then 1 else 0 := by
  have h := Spin.single_leg_selection n
  simp_rw [su2Spin_character_eq_U] at h
  rw [integral_complex_ofReal] at h
  have h2 : ((∫ g, (Chebyshev.U ℝ n).eval (su2HalfTr g) ∂H : ℝ) : ℂ) =
      (((if n=0 then 1 else 0 : ℝ)) : ℂ) := by rw [h]; split_ifs <;> simp
  exact_mod_cast h2

theorem canonical_weyl (f:ℝ→ℝ) (hf:Continuous f) :
    ∫ g, f (su2HalfTr g) ∂H =
       (1/Real.pi) * ∫ u in (0:ℝ)..2*Real.pi, f (Real.cos u) * Real.sin u ^ 2 :=
  ClassMeasure.integral_comp_su2HalfTr H su2HalfTr continuous_su2HalfTr su2HalfTr_mem_Icc canonical_U_moment f hf

#print axioms su2Spin_character_eq_U
#print axioms canonical_weyl
end LQG.Continuum.MatrixClass

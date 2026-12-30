import LQG.Canonical.HLLRectangularCertificate
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The actual local unbounded positive-gram rectangular convergence
is used with the usual strong-resolvent functional-calculus theorem.
In the source analytic note the latter is a standard universal
spectral theorem, not an HLL-specific estimate. This exact interface
records the distinction. Its application gives the inner J-limit of
the physically chosen bounded Yosida/fourth-root regulators. -/
namespace LQG.Canonical.HLLRectangularSpectralRegulators
open Filter Set
open scoped InnerProductSpace Topology LinearPMap
open LQG.Canonical.ReducedDustSpinCore LQG.Canonical.HLLNativeFiniteWords
open LQG.Canonical.ReducedDustGramOperator LQG.Canonical.HLLClosedGraphCutLimit
open LQG.Canonical.HLLRectangularResolvent LQG.Canonical.HLLRectangularCertificate
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*}

def BoundedSymPos (A : H →L[ℂ] H) : Prop :=
  (∀ x y, inner ℂ (A x) y = inner ℂ x (A y)) ∧
  ∀ x, 0≤(inner ℂ x (A x)).re

theorem finiteGram_sym_pos (b : HilbertBasis I ℂ H) (cap : I→ℕ)
    (hc : ∀ j,{i|cap i≤j}.Finite) (W : Word b) (J : ℕ) :
    BoundedSymPos (finiteGram b cap hc W J) := by
  constructor
  · intro x y
    exact (ContinuousLinearMap.adjoint_inner_left (rect b cap hc W J) y (rect b cap hc W J x)).trans
      (ContinuousLinearMap.adjoint_inner_right (rect b cap hc W J) x (rect b cap hc W J y)).symm
  · intro x
    rw [finiteGram_pair]
    exact @inner_self_nonneg ℂ H _ _ _ _

/-- Usual continuous bounded spectral functional calculus, only the
standard continuity theorem for strong resolvent convergence of
nonnegative self-adjoint operators. For the unbounded operand we pass
the actual closed operator T*T, not a finite or formal surrogate. -/
structure SpectralContinuity (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  boundedFC : (H →L[ℂ] H) → (ℝ → ℝ) → H →L[ℂ] H
  unboundedFC : (H →ₗ.[ℂ] H) → (ℝ → ℝ) → H →L[ℂ] H
  continuous_limit : ∀ (F : ℕ → H →L[ℂ] H) (T : H →ₗ.[ℂ] H),
    (∀ J,BoundedSymPos (F J)) → T.IsClosed → Dense (T.domain : Set H) →
    GramResolventLimit F T →
    ∀ (f : ℝ→ℝ), Continuous f → (∃ M,∀ s, |f s|≤M) → ∀ x : H,
      Tendsto (fun J : ℕ => boundedFC (F J) f x) atTop (𝓝 (unboundedFC (gram T) f x))

/-- The literal source local h=(T*T)^(1/4), regularized by the
bounded Yosida map x↦ℓ x/(ℓ+x); extend the scalar function harmlessly
to negative numbers by |s|^(1/4) because the physical Gram is positive. -/
def reg (ℓ s : ℝ) : ℝ := ℓ * |s|^(1/4:ℝ)/(ℓ+|s|^(1/4:ℝ))

theorem reg_nonnegative (ℓ s : ℝ) (hℓ : 0<ℓ) : 0≤reg ℓ s := by
  unfold reg
  positivity

theorem reg_le_level (ℓ s : ℝ) (hℓ : 0<ℓ) : reg ℓ s≤ℓ := by
  unfold reg
  have h : 0≤|s|^(1/4:ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  apply (div_le_iff₀ (by positivity : 0<ℓ+|s|^(1/4:ℝ))).2
  nlinarith

theorem reg_continuous (ℓ : ℝ) (hℓ : 0<ℓ) : Continuous (reg ℓ) := by
  have hc : Continuous (fun s : ℝ => |s|^(1/4:ℝ)) :=
    continuous_abs.rpow_const (fun s => Or.inr (by norm_num : (0:ℝ)≤1/4))
  unfold reg
  exact (continuous_const.mul hc).div (continuous_const.add hc) (fun s => by positivity)

theorem reg_monotone_level (s : ℝ) {ℓ k : ℝ} (hℓ : 0<ℓ) (hk : ℓ≤k) :
    reg ℓ s ≤ reg k s := by
  unfold reg
  have h : 0≤|s|^(1/4:ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  apply (div_le_div_iff₀ (by positivity : 0<ℓ+|s|^(1/4:ℝ))
    (by have : 0<k:=hℓ.trans_le hk;positivity : 0<k+|s|^(1/4:ℝ))).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sq_nonneg (|s|^(1/4:ℝ)))]

/-- Apply the universal spectral continuity theorem to the genuinely
proved rectangular Gram convergence for the original finite spin
word. No strong resolvent convergence premise remains. -/
theorem local_regulator_limit (S : SpectralContinuity H)
    (b : HilbertBasis I ℂ H) (cap : I→ℕ) (hc : ∀ j,{i|cap i≤j}.Finite) (W : Word b)
    (ℓ : ℝ) (hℓ : 0<ℓ) (x : H) :
    Tendsto (fun J : ℕ => S.boundedFC (finiteGram b cap hc W J) (reg ℓ) x)
      atTop (𝓝 (S.unboundedFC (gram (T0 b W).closure) (reg ℓ) x)) := by
  exact S.continuous_limit (finiteGram b cap hc W) (T0 b W).closure
    (finiteGram_sym_pos b cap hc W) (T0_closable b W).closure_isClosed
    ((spinCore_dense b).mono (T0 b W).le_closure.1)
    (rect_certificate b cap hc W) _ (reg_continuous ℓ hℓ)
    ⟨ℓ,fun s => by rw [abs_of_nonneg (reg_nonnegative ℓ s hℓ)]; exact reg_le_level ℓ s hℓ⟩ x

/-- Finite-vertex inner J-limit of the exact physical bounded
Yosida-fourth-root Hamiltonian, on every true initial state. -/
theorem physical_regulator_inner_limit (S : SpectralContinuity H) {V : Type*} [Fintype V]
    (b : HilbertBasis I ℂ H) (cap : I→ℕ) (hc : ∀ j,{i|cap i≤j}.Finite) (W : V→Word b)
    (ℓ : ℝ) (hℓ : 0<ℓ) (x : H) :
    Tendsto (fun J : ℕ => ∑ v, S.boundedFC (finiteGram b cap hc (W v) J) (reg ℓ) x) atTop
      (𝓝 (∑ v, S.unboundedFC (gram (T0 b (W v)).closure) (reg ℓ) x)) := by
  classical
  have h (U : Finset V) : Tendsto (fun J : ℕ => ∑ v∈U, S.boundedFC (finiteGram b cap hc (W v) J) (reg ℓ) x)
      atTop (𝓝 (∑ v∈U, S.unboundedFC (gram (T0 b (W v)).closure) (reg ℓ) x)) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert v U hv ih =>
      simp only [Finset.sum_insert hv]
      exact (local_regulator_limit S b cap hc (W v) ℓ hℓ x).add ih
  exact h Finset.univ

#print axioms reg_monotone_level
#print axioms local_regulator_limit
#print axioms physical_regulator_inner_limit
end
end LQG.Canonical.HLLRectangularSpectralRegulators

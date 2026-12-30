import LQG.Canonical.HLLRectangularSpectralRegulators
import Mathlib.Basic.ENNReal.Operations

/-! The genuine outer Yosida form sum in the existing physical-root
approximation proof. Prove the finite sum of local increasing forms
is exactly the full closed common-domain form. The standard universal
spectral monotone-convergence theorem and Kato monotone closed-form
resolvent theorem are separated as general inputs, as in the note. -/
namespace LQG.Canonical.HLLOrderedFormLimit
open Filter Set
open scoped InnerProductSpace Topology LinearPMap ENNReal
open LQG.Canonical.HLLRectangularSpectralRegulators
open LQG.Canonical.ReducedDustGramOperator LQG.Canonical.ReducedDustHilbertOperators
open LQG.Canonical.ReducedDustActualPositiveHamiltonian
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {V : Type*} [Fintype V]

def form (R : H →ₗ.[ℂ] K) (x : H) : ℝ≥0∞ := by
  classical
  exact if hx : x∈R.domain then ENNReal.ofReal ((inner ℂ (R ⟨x,hx⟩) (R ⟨x,hx⟩)).re) else ⊤

def boundedForm (A : H →L[ℂ] H) (x : H) : ℝ≥0∞ :=
  ENNReal.ofReal (inner ℂ x (A x)).re

theorem stack_form_exact (R : V → H →ₗ.[ℂ] H) (x : H) :
    form (stack R) x = ∑ v, form (R v) x := by
  classical
  by_cases hx : x ∈ (stack R).domain
  · have h (v : V) : x ∈ (R v).domain := (mem_commonDomain R x).1 hx v
    rw [form,dif_pos hx,stack_inner R ⟨x,hx⟩ ⟨x,hx⟩,Complex.re_sum]
    simp_rw [form,dif_pos (h _)]
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro v _
    exact @inner_self_nonneg ℂ H _ _ _ _
  · have hh : ∃ v, x∉(R v).domain := by
      by_contra! hn
      exact hx ((mem_commonDomain R x).2 hn)
    obtain ⟨v,hv⟩ := hh
    have he : form (R v) x = ⊤ := by simp [form,hv]
    rw [form,dif_neg hx,eq_comm,ENNReal.sum_eq_top]
    exact ⟨v,Finset.mem_univ _,he⟩

theorem bounded_sum_form (A : V→H→L[ℂ] H) (hA : ∀ v,BoundedSymPos (A v)) (x : H) :
    boundedForm (∑ v,A v) x = ∑ v,boundedForm (A v) x := by
  simp only [boundedForm,sum_apply,inner_sum,Complex.re_sum]
  exact ENNReal.ofReal_sum_of_nonneg (fun v _ => (hA v).2 x)

theorem sup_finite_sum (a : V→ℕ→ℝ≥0∞) (ha : ∀ v,Monotone (a v)) :
    (⨆ n,∑ v,a v n) = ∑ v,⨆ n,a v n := by
  classical
  have h (U : Finset V) : (⨆ n,∑ v∈U,a v n) = ∑ v∈U,⨆ n,a v n := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert v U hv ih =>
      simp only [Finset.sum_insert hv]
      rw [←ih]
      exact (ENNReal.iSup_add_iSup_of_monotone (ha v)
        (fun n m hnm => Finset.sum_le_sum (fun w _ => ha w hnm))).symm
  exact h Finset.univ

/-- Standard general positive spectral form limit: apply monotone
convergence of spectral measures to the function
ℓ s^(1/4)/(ℓ+s^(1/4)) and a true positive octic root R. The source
unbounded spectral calculus theorem gives this on every vector,
including infinite value outside Dom R. -/
structure SpectralFormContinuation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] extends SpectralContinuity H where
  regular_positive : ∀ (A : H →ₗ.[ℂ] H),
    IsSelfAdjoint A → Positive A → ∀ n : ℕ, BoundedSymPos (unboundedFC A (reg (n+1)))
  regular_mono : ∀ (A : H →ₗ.[ℂ] H), IsSelfAdjoint A → Positive A → ∀ x : H,
    Monotone (fun n : ℕ => boundedForm (unboundedFC A (reg (n+1))) x)
  regular_sup : ∀ (A R : H →ₗ.[ℂ] H), IsSelfAdjoint A → Positive A →
    IsSelfAdjoint R → Positive R → (∀ x y, powerGraph R 8 x y ↔ (x,y)∈A.graph) →
    ∀ x : H, (⨆ n : ℕ, boundedForm (unboundedFC A (reg (n+1))) x) = form R x

/-- General monotone closed-form representation/convergence theorem.
Only its standard graph-domain form is exposed, not any particular
HLL geometry, primitive, or approximation result. -/
def MonotoneClosedFormTheorem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Prop :=
  ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (R : H →ₗ.[ℂ] K) (A : ℕ → H →L[ℂ] H),
    R.IsClosed → Dense (R.domain : Set H) →
    (∀ n,BoundedSymPos (A n)) →
    (∀ x,Monotone (fun n => boundedForm (A n) x)) →
    (∀ x,(⨆ n, boundedForm (A n) x)=form R x) →
    ∀ x : H, ∃ u : ℕ→H, ∃ z : H,
       (∀ n,u n + A n (u n)=x) ∧ (z,x-z)∈(gram R).graph ∧ Tendsto u atTop (𝓝 z)

/-- Actual full local-root form sum, including vectors outside one
or more local fractional domains. No common finite-spin form core
of the maximal intersection is assumed. -/
theorem full_outer_form_limit (S : SpectralFormContinuation H)
    (A R : V → H →ₗ.[ℂ] H)
    (hA : ∀ v, IsSelfAdjoint (A v) ∧ Positive (A v))
    (hR : ∀ v, IsSelfAdjoint (R v) ∧ Positive (R v) ∧
      ∀ x y, powerGraph (R v) 8 x y ↔ (x,y)∈(A v).graph)
    (x : H) :
    (⨆ n : ℕ, boundedForm (∑ v,S.unboundedFC (A v) (reg (n+1))) x) =
      form (stack R) x := by
  simp_rw [bounded_sum_form _ (fun v => S.regular_positive (A v) (hA v).1 (hA v).2 _)]
  rw [sup_finite_sum _ (fun v => S.regular_mono (A v) (hA v).1 (hA v).2 x),
    stack_form_exact]
  apply Finset.sum_congr rfl
  intro v _
  exact S.regular_sup (A v) (R v) (hA v).1 (hA v).2 (hR v).1 (hR v).2.1 (hR v).2.2 x

#print axioms stack_form_exact
#print axioms sup_finite_sum
#print axioms full_outer_form_limit
end
end LQG.Canonical.HLLOrderedFormLimit

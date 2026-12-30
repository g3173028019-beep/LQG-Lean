import LQG.Canonical.HLLActualSpinCutProjection

/-! The exact analytic-vector estimate used in the existing original
HLL square ESA proof: each application of the doubled symmetric
operator grows its spin cap by a fixed amount, and its norm at most
linearly in the current cap. In particular the estimate is factorial
in n for the doubled operator, NOT factorial in n for its square. -/
namespace LQG.Canonical.HLLFiniteCapAnalyticVectors
open HLLActualSpinCutProjection ReducedDustSpinCore
open scoped InnerProductSpace LinearPMap
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {I : Type*} (b : HilbertBasis I ℂ H) (cap : I→ℕ)

def power (A : spinCore b→ₗ[ℂ] spinCore b) (x : spinCore b) : ℕ→spinCore b
  | 0 => x
  | n+1 => A (power A x n)

theorem power_graded (A : spinCore b→ₗ[ℂ] spinCore b) (r : ℕ)
    (h : ∀ J (u : spinCore b),u.val∈cut b cap J → (A u).val∈cut b cap (J+r))
    (x : spinCore b) (J : ℕ) (hx : x.val∈cut b cap J) (n : ℕ) :
    (power b A x n).val∈cut b cap (J+r*n) := by
  induction n with
  | zero => simpa [power] using hx
  | succ n ih =>
    have hh := h (J+r*n) (power b A x n) ih
    simpa only [power,Nat.mul_succ,Nat.add_assoc] using hh

theorem power_factorial (A : spinCore b→ₗ[ℂ] spinCore b) (r : ℕ) (C : ℝ)
    (hC : 0≤C)
    (h : ∀ J (u : spinCore b),u.val∈cut b cap J → (A u).val∈cut b cap (J+r))
    (hbound : ∀ J (u : spinCore b),u.val∈cut b cap J → ‖(A u).val‖≤C*(1+J)*‖u.val‖)
    (x : spinCore b) (J : ℕ) (hx : x.val∈cut b cap J) (n : ℕ) :
    ‖(power b A x n).val‖≤(C*(1+J+r))^n*(n.factorial:ℝ)*‖x.val‖ := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    have hg := power_graded b cap A r h x J hx n
    have hh := hbound (J+r*n) (power b A x n) hg
    have he : (1:ℝ)+(J+r*n : ℕ)≤(1+J+r)*(n+1) := by
      push_cast
      have hJn : 0≤(1+(J:ℝ))*(n:ℝ) := by positivity
      nlinarith
    have hn : 0≤C*(1+J+r:ℝ) := by positivity
    have hn' : 0≤C*(1+(J+r*n:ℕ):ℝ) := by positivity
    calc
      ‖(power b A x (n+1)).val‖≤C*(1+(J+r*n:ℕ))*‖(power b A x n).val‖ := hh
      _≤C*(1+(J+r*n:ℕ))*((C*(1+J+r))^n*(n.factorial:ℝ)*‖x.val‖) :=
        mul_le_mul_of_nonneg_left ih hn'
      _≤(C*(1+J+r)*(n+1))*((C*(1+J+r))^n*(n.factorial:ℝ)*‖x.val‖) := by
        have hh' := mul_le_mul_of_nonneg_left he hC
        rw [←mul_assoc] at hh'
        exact mul_le_mul_of_nonneg_right hh' (by positivity)
      _=_ := by rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ];ring

theorem every_core_analytic (A : spinCore b→ₗ[ℂ] spinCore b) (r : ℕ) (C : ℝ)
    (hC : 0≤C)
    (h : ∀ J (u : spinCore b),u.val∈cut b cap J → (A u).val∈cut b cap (J+r))
    (hbound : ∀ J (u : spinCore b),u.val∈cut b cap J → ‖(A u).val‖≤C*(1+J)*‖u.val‖) :
    ∀ x : spinCore b, ∃ M≥0,∀ n,‖(power b A x n).val‖≤M^n*(n.factorial:ℝ)*‖x.val‖ := by
  intro x
  obtain ⟨J,hJ⟩ := core_cut_exhaustion b cap x.val x.property
  exact ⟨C*(1+J+r),by positivity, fun n=>power_factorial b cap A r C hC h hbound x J hJ n⟩

/-- Universal analytic-vector square criterion, used as the standard
Nelson theorem plus spectral analytic matrix-coefficient consequence.
The proof of the square conclusion uses a bounded entire real-analytic
unitary matrix coefficient with f''=f (not that A² has analytic vectors).
This is a general operator theorem interface, with no reference to HLL. -/
def NelsonSquareCriterion : Prop :=
  ∀ (A : spinCore b→ₗ[ℂ] spinCore b) (S : H→ₗ.[ℂ] H),
    (∀ x y,inner ℂ (A x : H) y.val = inner ℂ x.val (A y : H)) →
    (∀ x : spinCore b,∃ M≥0,∀ n,‖(power b A x n).val‖≤M^n*(n.factorial:ℝ)*‖x.val‖) →
    S.domain=spinCore b →
    (∀ x : spinCore b,(x.val,(A (A x) : H))∈S.graph) →
    IsSelfAdjoint S.closure

theorem finite_cap_square (nelson : NelsonSquareCriterion b)
    (A : spinCore b→ₗ[ℂ] spinCore b) (S : H→ₗ.[ℂ] H)
    (r : ℕ) (C : ℝ) (hC : 0≤C)
    (hsym : ∀ x y,inner ℂ (A x : H) y.val=inner ℂ x.val (A y : H))
    (h : ∀ J (u : spinCore b),u.val∈cut b cap J → (A u).val∈cut b cap (J+r))
    (hbound : ∀ J (u : spinCore b),u.val∈cut b cap J → ‖(A u).val‖≤C*(1+J)*‖u.val‖)
    (hd : S.domain=spinCore b) (hg : ∀ x : spinCore b,(x.val,(A (A x) : H))∈S.graph) :
    IsSelfAdjoint S.closure :=
  nelson A S hsym (every_core_analytic b cap A r C hC h hbound) hd hg

#print axioms power_factorial
#print axioms finite_cap_square
end
end LQG.Canonical.HLLFiniteCapAnalyticVectors

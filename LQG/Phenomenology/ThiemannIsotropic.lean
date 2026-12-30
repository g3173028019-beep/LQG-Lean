import LQG.Phenomenology.FlatFLRWHamiltonian

/-!
# Thiemann-regularized mLQC-I is not the standard isotropic bounce
The effective Hamiltonian for Bianchi I (separately regulated Euclidean and
Lorentzian pieces) is that of arXiv:2603.18175, eqs. (10)–(12).
We reduce the *cyclic anisotropic expression* to the isotropic density
polynomial, differentiate it for H, resolve its two branches and distinguish
their zero-density Hubble limits. All claims in this leaf are effective.
-/
namespace LQG.Phenomenology.Thiemann

open LQG.Phenomenology.FlatFLRW
noncomputable section

def A (M : Model) : ℝ := 1 + M.γ^2
def lorentz (M : Model) : ℝ := A M/(4*M.γ^2)

def pairTerm (M : Model) (x y z : ℝ) : ℝ :=
  Real.sin x*Real.sin y*(1-lorentz M*(Real.cos x+Real.cos z)*(Real.cos y+Real.cos z))

/-- Gravitational Hamiltonian per physical volume is F/(8πGλ²).
The h_i used here are dimensionless μ̄_i c_i, not the dimensionful b. -/
def F (M : Model) (x y z : ℝ) : ℝ :=
  pairTerm M x y z + pairTerm M y z x + pairTerm M z x y

def anisotropicConstraint (M : Model) (x y z V E : ℝ) : ℝ :=
  V * F M x y z / (8*Real.pi*M.G*M.lam^2) + E

def densityX (M : Model) (x : ℝ) : ℝ := rhoC M * x * (1-A M*x)
def maximumDensity (M : Model) : ℝ := rhoC M / (4*A M)
def hubblePhase (M : Model) (h : ℝ) : ℝ :=
  Real.sin h * Real.cos h * (1-2*A M*(Real.sin h)^2) / (M.γ*M.lam)
def hubbleSqX (M : Model) (x : ℝ) : ℝ :=
  x*(1-x)*(1-2*A M*x)^2/(M.γ^2*M.lam^2)

theorem A_pos (M : Model) : 0 < A M := by unfold A; positivity

theorem iso_reduction (M : Model) (h : ℝ) :
    -(F M h h h)/(8*Real.pi*M.G*M.lam^2) = densityX M (Real.sin h ^ 2) := by
  have hc : Real.cos h ^ 2 = 1-Real.sin h^2 := by linarith [Real.sin_sq_add_cos_sq h]
  unfold F pairTerm lorentz densityX rhoC A
  field_simp [M.γ_pos.ne', M.G_pos.ne', M.lam_pos.ne', Real.pi_ne_zero]
  linear_combination (12 * Real.sin h ^ 2 * (1+M.γ^2)) * hc

/-- The isotropic constraint is obtained before taking its b derivative,
rather than transplanting the standard LQC Hubble equation. -/
theorem iso_constraint (M : Model) (b V E : ℝ) :
    anisotropicConstraint M (M.lam*b) (M.lam*b) (M.lam*b) V E =
      -(V * densityX M (Real.sin (M.lam*b)^2)) + E := by
  rw [← iso_reduction]
  unfold anisotropicConstraint
  ring

theorem densityX_deriv (M : Model) (x : ℝ) :
    HasDerivAt (densityX M) (rhoC M * (1-2*A M*x)) x := by
  have lin := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).const_mul (A M))
  apply (((hasDerivAt_id x).const_mul (rhoC M)).mul lin).congr_deriv
  simp only [id_eq,mul_one,Pi.sub_apply]
  ring

theorem actual_hubble (M : Model) (b V E : ℝ) :
    -(bracket M) * deriv (fun u => anisotropicConstraint M (M.lam*u) (M.lam*u) (M.lam*u) V E) b =
      3*V*hubblePhase M (M.lam*b) := by
  have hrew : (fun u => anisotropicConstraint M (M.lam*u) (M.lam*u) (M.lam*u) V E) =
      (fun u => -(V * densityX M (Real.sin (M.lam*u)^2))+E) := by
    funext u; exact iso_constraint M u V E
  have hs := ((Real.hasDerivAt_sin _).comp b ((hasDerivAt_id b).const_mul M.lam)).pow 2
  have hd := (((((densityX_deriv M _).comp b hs).const_mul V).neg).add_const E)
  simp only [Pi.neg_apply,Pi.pow_apply,Function.comp_def,id_eq] at hd
  rw [hrew, hd.deriv]
  unfold bracket rhoC hubblePhase
  simp only [Nat.cast_ofNat,pow_one,Nat.reduceSub,mul_one]
  field_simp [M.γ_pos.ne',M.lam_pos.ne',M.G_pos.ne',Real.pi_ne_zero]
  <;> ring

theorem hubble_square (M : Model) (h : ℝ) :
    (hubblePhase M h)^2 = hubbleSqX M ((Real.sin h)^2) := by
  have hc : Real.cos h^2 = 1-Real.sin h^2 := by linarith [Real.sin_sq_add_cos_sq h]
  unfold hubblePhase hubbleSqX
  rw [div_pow, mul_pow, mul_pow, mul_pow, hc]

/-- Completed-square discriminant: the two roots coalesce at ρc/(4A). -/
theorem discriminant (M : Model) (x : ℝ) :
    1-densityX M x / maximumDensity M = (1-2*A M*x)^2 := by
  unfold densityX maximumDensity
  field_simp [(rhoC_pos M).ne', (A_pos M).ne']
  <;> ring

theorem bound_and_contact (M : Model) (x : ℝ) :
    densityX M x ≤ maximumDensity M ∧
    (densityX M x = maximumDensity M ↔ x=1/(2*A M)) := by
  have hc : 0 < maximumDensity M := div_pos (rhoC_pos M) (mul_pos (by norm_num) (A_pos M))
  have hd := discriminant M x
  constructor
  · apply (div_le_one hc).1; nlinarith [sq_nonneg (1-2*A M*x)]
  · constructor
    · intro h
      rw [h, div_self hc.ne'] at hd
      have hz : 1-2*A M*x=0 := by nlinarith [sq_nonneg (1-2*A M*x)]
      apply (eq_div_iff (mul_ne_zero (by norm_num) (A_pos M).ne')).2
      linarith
    · rintro rfl
      unfold densityX maximumDensity
      field_simp [(A_pos M).ne']
      <;> ring

theorem both_holonomy_branches (M : Model) (x : ℝ) :
    x=(1-Real.sqrt (1-densityX M x/maximumDensity M))/(2*A M) ∨
    x=(1+Real.sqrt (1-densityX M x/maximumDensity M))/(2*A M) := by
  rw [discriminant, Real.sqrt_sq_eq_abs]
  by_cases h : 0 ≤ 1-2*A M*x
  · left; rw [abs_of_nonneg h]; field_simp [(A_pos M).ne']; ring
  · right; rw [abs_of_neg (lt_of_not_ge h)]; field_simp [(A_pos M).ne']; ring

/-- Vanishing density has a GR root (H²=0) and an inequivalent de Sitter
root (Λeff=3/[λ²(1+γ²)²]). The expanding/contracting sign is not squared
away in actual_hubble; no claim about generic anisotropic attraction here. -/
theorem zero_density_sectors (M : Model) :
    (∀ x, densityX M x = 0 ↔ x=0 ∨ x=1/(A M)) ∧
    hubbleSqX M 0 = 0 ∧ hubbleSqX M (1/A M)=1/(M.lam^2*(A M)^2) := by
  constructor
  · intro x
    unfold densityX
    rw [mul_eq_zero, mul_eq_zero]
    simp only [(rhoC_pos M).ne',false_or]
    constructor
    · rintro (hx|hx)
      · exact Or.inl hx
      · right; apply (eq_div_iff (A_pos M).ne').2; linarith
    · rintro (hx|rfl)
      · exact Or.inl hx
      · right; field_simp [(A_pos M).ne']; ring
  · constructor
    · simp [hubbleSqX]
    · unfold hubbleSqX A
      have ha : 1+M.γ^2 ≠ 0 := by positivity
      field_simp [ha,M.γ_pos.ne',M.lam_pos.ne']
      <;> ring

end
end LQG.Phenomenology.Thiemann

#print axioms LQG.Phenomenology.Thiemann.actual_hubble
#print axioms LQG.Phenomenology.Thiemann.zero_density_sectors

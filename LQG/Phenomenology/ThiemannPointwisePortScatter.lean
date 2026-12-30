import Std
/-! The two lowest physical sites of the original mLQC-I affine chart are
positive averages of h₀ and of h₀−h₁. Here hₙ(t)=y^(n+1) exp(−y)/n!,
y=exp(t+u), u≥0. Exact differential ladder and its iterative budget;
the actual Hilbert-space and scattering comparison is in the companion note. -/
namespace LQG.Phenomenology.ThiemannPointwisePortScatter
open Std Lean.Grind

def deriv (n p p₁ : Rat) : Rat := (n+1)*(p-p₁)
def potential (g h n p₂ : Rat) : Rat := g*h*(n+1)*(n+2)*p₂
def ladder (g h n p p₁ p₂ : Rat) : Rat :=
 -(n+1)^2*p+(n+1)*(2*n+3)*p₁-(1+g*h)*(n+1)*(n+2)*p₂

theorem bessel_on_shifted_gamma (g h n p p₁ p₂ : Rat) :
  -(deriv n (deriv n p p₁) (deriv (n+1) p₁ p₂))-potential g h n p₂
     =ladder g h n p p₁ p₂ := by dsimp [deriv,potential,ladder]; grind

def absRow (g h n : Rat) : Rat :=
 (n+1)^2+(n+1)*(2*n+3)+(1+g*h)*(n+1)*(n+2)
theorem margin (g h n : Rat) :
  (4+g)*(n+1)*(n+2)-absRow g h n
   =(n+1)*(2+g*(n+2)*(1-h)) := by dsimp [absRow]; grind

/-- Exact all-iteration product of the two newly reachable indices,
without dividing by a factorial inside the induction. -/
def indexBudget (n : Nat) : Nat → Nat
 | 0 => 1
 | m+1 => indexBudget n m*(n+2*m+1)*(n+2*m+2)

def fac : Nat → Nat
 | 0 => 1
 | n+1 => fac n * (n+1)

theorem indexBudget_factorial (n m : Nat) :
    fac n * indexBudget n m = fac (n+2*m) := by
  induction m with
  | zero => simp [indexBudget]
  | succ m ih =>
    have hj : n+2*(m+1)=(n+2*m)+2 := by omega
    rw [hj, indexBudget]
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ih]
    simp [fac, Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]

theorem first_port (p p₁ : Rat) : deriv 0 p p₁=p-p₁ := by dsimp [deriv]; grind

/-- Inverting the actual boundary equation acts on both transfer errors;
replacing just the incident port by the reference amplitude is incorrect. -/
theorem two_sided_defect (in₁ in₂ out₁ out₂ r₁ r₂ t₁ t₂
    u₁₁ u₁₂ u₂₁ u₂₂ : Rat)
    (e₁ : out₁+t₁=u₁₁*(in₁+r₁)+u₁₂*(in₂+r₂))
    (e₂ : out₂+t₂=u₂₁*(in₁+r₁)+u₂₂*(in₂+r₂)) :
    out₁-(u₁₁*in₁+u₁₂*in₂)=u₁₁*r₁+u₁₂*r₂-t₁
    ∧ out₂-(u₂₁*in₁+u₂₂*in₂)=u₂₁*r₁+u₂₂*r₂-t₂ := by grind

end LQG.Phenomenology.ThiemannPointwisePortScatter
#print axioms LQG.Phenomenology.ThiemannPointwisePortScatter.bessel_on_shifted_gamma
#print axioms LQG.Phenomenology.ThiemannPointwisePortScatter.indexBudget_factorial

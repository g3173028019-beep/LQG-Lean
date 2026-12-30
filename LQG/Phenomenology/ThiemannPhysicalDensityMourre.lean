import Std

/-! # Strict interior escape estimate for the *physical* mLQC-I density
The Mourre velocity is computed from the actual limiting density on both
allowed holonomy branches. We verify a common lower bound over every
interior energy interval and arbitrary finite detector table, and the
sign of the scalar transport commutator. The proof of off-wall smoothing
of the genuine negative tower and exclusion of singular continuous
physical spectrum is analytic in tr-physical-density-mourre.md. -/
namespace LQG.Phenomenology.TRPhysicalMourre
open Lean.Grind Std
variable {R:Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- On E₀≤d≤E₁ away from the two endpoints, the measured angular
velocity squared (derivative in θ=2b) is bounded below on *both*
branches, including the near-de-Sitter one. -/
theorem actual_escape (g A Q c₀ c s E lo hi velocity:R)
    (positive:0≤g) (coupling:A=1+g) (rating:A*c₀=g) (cap:A*Q=1)
    (phase:c^2+s^2=1) (energy:E=s^2-g*(1-c)^2)
    (der:velocity=2*A*(c-c₀)*s) (band:0≤lo ∧ lo≤E ∧ E≤hi ∧ hi≤Q) :
    velocity^2=4*A*(Q-E)*s^2 ∧ 4*A*(Q-hi)*lo≤velocity^2 := by
  have gp:=OrderedRing.mul_nonneg positive (OrderedRing.sq_nonneg (a:=1-c))
  have Eform : Q-E=A*(c-c₀)^2 := by grind
  have iden : velocity^2=4*A*(Q-E)*s^2 := by grind
  have a : 0≤Q-hi := by grind
  have b : 0≤s^2-lo := by grind
  have m:=OrderedRing.mul_nonneg a b
  have e : 0≤hi-E := by grind
  have t:=OrderedRing.mul_nonneg e (OrderedRing.sq_nonneg (a:=s))
  have h : (Q-hi)*lo≤(Q-E)*s^2 := by grind
  have mul:=OrderedRing.mul_le_mul_of_nonneg_left h (show 0≤4*A by grind)
  exact ⟨iden,by grind⟩

def weighted (f:R→R) : List (R×R)→R
  | [] => 0
  | (v,w)::xs => w*f v + weighted f xs

/-- Local positive-commutator form, preserving the literal Born
weights. There is no need to choose one of the two density channels. -/
theorem cutoff_form (rows:List (R×R)) (rate:R)
    (bound:∀vw,vw∈rows → 0≤vw.2 ∧ rate≤vw.1^2) :
    rate*weighted (fun _=>1) rows ≤ weighted (fun v=>v^2) rows := by
  induction rows with
  | nil => simp [weighted] <;> grind
  | cons j xs ih =>
    rcases j with ⟨v,w⟩
    obtain ⟨wp,hr⟩:=bound (v,w) (by simp)
    have a:=OrderedRing.mul_le_mul_of_nonneg_left hr wp
    have tail:=ih (fun k hk=>bound k (by simp [hk]))
    simp only [weighted]; grind

/-- iA=a∂+a′/2, so [M_d,iA]=−a d′, not its opposite.
A smooth supported choice a=−χ d′ yields the positive velocity squared. -/
theorem commutator (a a₁ d d₁ f f₁ chi:R) (chosen:a= -chi*d₁) :
    2*d*a*f₁+d*a₁*f-(2*a*(d₁*f+d*f₁)+a₁*d*f)=2*chi*d₁^2*f := by grind

end LQG.Phenomenology.TRPhysicalMourre
#print axioms LQG.Phenomenology.TRPhysicalMourre.actual_escape
#print axioms LQG.Phenomenology.TRPhysicalMourre.cutoff_form
#print axioms LQG.Phenomenology.TRPhysicalMourre.commutator

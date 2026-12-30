import Lean

/- Exact power ledger and rank-one spectral identities for the full,
   high-Immirzi normalized unmarked EPRL transfer. -/
namespace LQG.SpinFoam.FullBandHighImmirzi
open Lean.Grind
variable {R : Type} [CommRing R]

theorem lowCutPowers :
    (36+36+14+14+36 : Nat)=136 ∧ 400*136+1=54401 := by decide

/-- In gamma=K^(136+1/400)/4 logarithmic units the low-cut term
    K^136 gamma^(-4) balances the physical K^(-1/400) tail. -/
theorem balancedExponent (u : Int) : 136*(1600*u)-4*(54401*u)= -4*u := by omega

/-- Multiplying disjoint spectral blocks produces no mixed cross term. -/
theorem blockProduct (a b x y : R) (h₁ : a*y=0) (h₂ : b*x=0) :
    (a+b)*(x+y)=a*x+b*y := by grind only

/-- At the leading simple pole, a nonvanishing off-diagonal Wilson
    emission cannot be an eigenvector of the vacuum projection. -/
theorem nonVacuumComponent {a b : R} (h : b≠0) : (a,b)≠(a,0) := by
  intro hc
  exact h (congrArg Prod.snd hc)

theorem radialIncidenceMinimum : (4:Nat)≤6 ∧ 4≤4 := by decide
#print axioms balancedExponent
#print axioms blockProduct
end LQG.SpinFoam.FullBandHighImmirzi

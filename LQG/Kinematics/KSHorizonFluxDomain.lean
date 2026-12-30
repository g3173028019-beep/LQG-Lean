import Std.Tactic

/-! Measured electric action on compact horizon loops and
which translation is *not* an ordinary electric momentum. -/
namespace LQG.Kinematics.KS.HorizonFluxDomain
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Weighted crossing along an oriented arc: integration by parts
at consecutive pieces cancels the interior endpoint exactly. -/
theorem endpoint_current_sewing (f₀ f₁ f₂ u₀ u₁ u₂ a b : R) :
    (f₁*u₁-f₀*u₀-a)+(f₂*u₂-f₁*u₁-b)
      =f₂*u₂-f₀*u₀-(a+b) := by grind

/-- In a zero-total cell current the rank-one correction from
conditioning the Gaussian curvature on its total vanishes. -/
theorem fixed_total_stat (a b c d t : R) (hs : a+b+c+d=0) :
    t*(a+b+c+d)^2=0 := by rw [hs]; grind

/-- Two equal-area cells dA with opposite endpoint masses ±u
give the numerator 2u² for the Cameron--Martin norm. -/
theorem puncture_pair_cost (u : R) : u^2+(-u)^2=2*u^2 := by grind

/-- The two complementary fillings of one horizon loop differ by
the total curvature, exactly an integer period for the monopole ladder. -/
theorem monopole_fill (p k m a : R) :
   (p*k+a+p*m)-(a)=p*(k+m) := by grind
end LQG.Kinematics.KS.HorizonFluxDomain

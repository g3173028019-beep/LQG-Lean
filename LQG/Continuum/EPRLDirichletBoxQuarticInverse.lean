import Std

/-! Finite norm-scale bookkeeping for the improved true native
Dirichlet-box normal inverse. Fourier quotient, periodic rod loops
and the actual Korn/extension argument are in the analytic note. -/
namespace LQG.Continuum.EPRLDirichletBoxQuarticInverse

theorem quotientScale :
    (2:Nat)*2=4 ∧ 4<24 := by decide +kernel

theorem meanLoopScale :
    (3:Nat)+1=4 ∧ 4/2=2 := by decide +kernel

theorem distanceCompose (a e : Rat) (n : Rat)
    (hn : 0≤n^2) (he : 0≤e)
    (h : a≤n^2*e) : a^2≤n^4*e^2 ∨ a<0 := by
  by_cases ha : a<0
  · exact Or.inr ha
  · apply Or.inl
    have ha' : 0≤a := by grind
    have h1:=Rat.mul_nonneg (show 0≤n^2*e-a by grind)
      (show 0≤n^2*e+a by grind)
    grind

theorem actualProjectionDistance (dFull dBox e : Rat)
    (h : dFull≤dBox) (h' : e≤dFull) : e≤dBox := by grind

end LQG.Continuum.EPRLDirichletBoxQuarticInverse

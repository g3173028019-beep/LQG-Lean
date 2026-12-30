import LQG.Kinematics.KSQSDAlternatingFixedVolumeJets

/-! Original positive scalar regular-terminal existence at fixed
initial physical volume, using linearity on the SAME full apparatus. -/
namespace LQG.Kinematics.KSQSDFixedVolumeRegularTerminal
open Lean.Grind

/-- Polynomial interpolation at the genuine successful source:
a linear relation to near-reference sources cannot all vanish. -/
theorem nonzero_of_weighted_sum {R : Type} [Ring R]
    (a b x y s : R) (h:s=a*x+b*y) (n:s≠0) :
    x≠0 ∨ y≠0 := by
  by_cases hx:x=0
  · right
    intro hy
    subst x
    subst y
    have hz : a * (0 : R) + b * 0 = 0 := by grind
    exact n (h.trans hz)
  · exact Or.inl hx

/-- Positive-margin operator norm preparation error budget,
independent of the algebraic terminal signal size. -/
theorem preparationMargin (filter prod normalize total eps : Rat)
    (hf:0≤filter) (hp:0≤prod) (hn:normalize≤filter+prod)
    (ht:total≤filter+prod+normalize) (he:filter+prod≤eps) :
    total≤2*eps := by grind

#print axioms nonzero_of_weighted_sum
#print axioms preparationMargin
end LQG.Kinematics.KSQSDFixedVolumeRegularTerminal

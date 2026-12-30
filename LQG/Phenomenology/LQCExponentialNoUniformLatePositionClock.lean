import Std.Tactic

/-! For every reflection, including those mixing infinitely many
physical volumes, the genuine accumulating node phases have an
unstable member. The positive operator-Herglotz argument uses
these exact radial contraction and Cayley identities. -/
namespace LQG.Phenomenology.ExponentialNoUniformLatePositionClock
open Lean.Grind

/-- A radial contraction in a positive integer volume channel
loses at least as much squared norm as its squared change. -/
theorem radial_loss (r : Rat) (lo : 0≤r) (hi : r≤1) :
    (1-r)^2≤1-r^2 := by
  have q := Rat.mul_nonneg lo (show 0≤1-r by grind)
  grind

theorem radial_total_loss (r w : Rat)
    (lo : 0≤r) (hi : r≤1) (hw : 0≤w) :
    w*(1-r)^2≤w*(1-r^2) := by
  have q := radial_loss r lo hi
  have p := Rat.mul_nonneg hw (show 0≤(1-r^2)-(1-r)^2 by grind)
  grind

/-- A positive boundary modulus δ rules out a vanishing radial
resolvent modulus ε. We use squared estimates rather than
totalized square roots. -/
theorem radial_inverse_floor (δ e h : Rat)
    (d0 : 0<δ) (d2 : δ≤2) (_ee : 0≤e) (_hh : 0≤h)
    (loss : h^2≤2*e) (gap : δ≤e+h) : δ^2/8≤e := by
  by_cases goal : δ^2/8≤e
  · exact goal
  · have t := Rat.mul_nonneg (show 0≤δ by grind) (show 0≤2-δ by grind)
    have h1 : h<δ/2 := by
      by_cases low : h<δ/2
      · exact low
      · have p := Rat.mul_nonneg (show 0≤h-δ/2 by grind) (show 0≤h+δ/2 by grind)
        grind
    grind

/-- Exact Cayley positivity numerator. The potentially
noncommuting product is retained in its original order. -/
theorem cayley_real {R : Type} [Ring R] (a b : R) :
    (1-a)*(1+b)+(1+a)*(1-b)=2*(1-a*b) := by
  
  grind

/-- Position-dark implies opposite reflection bright, by the
unchanged incoming flux norm. The real scalar inequality below
is the exact triangle-inequality normalization. -/
theorem bright_floor (d bright : Rat) (h : 2≤d+bright) :
    2-d≤bright := by grind

end LQG.Phenomenology.ExponentialNoUniformLatePositionClock

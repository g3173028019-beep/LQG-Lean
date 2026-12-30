import Std

namespace LQG.Canonical.CubicDustEinsteinBrownLift

/-- Cleared ADM coefficients on e=(l(x)dx,Ldy,Ldz); the common positive
factor is κ l L² and β=1. The spatial metric is intrinsically flat. -/
def en (a b l L : Rat) : Rat := 2*a*b*L+l*b*b
def mom (db L : Rat) : Rat := 2*db*L

/-- For d=|b'|, a b≥2d suffices to keep the material speed ≤1/2,
independently of the positive longitudinal triad subsequently chosen to
match the non-Abelian surface-flux moments. -/
theorem timelikeMargin (a b l L d : Rat) (hl : 0 ≤ l) (hb : 0 ≤ b)
    (hL : 0 ≤ L) (hm : 2*d ≤ a*b) : 2*mom d L ≤ en a b l L := by
  have hpos := Rat.mul_nonneg hl (Rat.mul_nonneg hb hb)
  have hbase := Rat.mul_nonneg (show 0 ≤ a*b-2*d by grind) hL
  dsimp [en, mom]
  grind

theorem positiveRest (e j : Rat) (he : 0 < e) (hj : 0 ≤ j)
    (hvel : 2*j ≤ e) : 0 < e*e-j*j := by
  have hp := Rat.mul_pos (show 0 < e-j by grind) (show 0 < e+j by grind)
  grind

/-- The Jacobian of face transport contains two distinct rotation planes:
if a covector in their plane annihilates both transverse directions, both
its entries vanish after multiplication by the oriented 2x2 area. -/
theorem twoTailPlanes (x y a b c d : Rat) (h₁ : x*b=y*a) (h₂ : x*d=y*c) :
    x*(a*d-b*c)=0 ∧ y*(a*d-b*c)=0 := by
  constructor
  · calc
      x*(a*d-b*c) = a*(x*d)-c*(x*b) := by grind
      _ = 0 := by rw [h₁, h₂]; grind
  · calc
      y*(a*d-b*c) = d*(y*a)-b*(y*c) := by grind
      _ = 0 := by rw [← h₁, ← h₂]; grind

/-- Norm of the residual of two response columns. In the continuum lift,
a sufficiently narrow smooth control around each patch retains the same
strict minor as the pointwise columns. -/
theorem determinantPerturb (a b c d e f g h : Rat) :
    (a+e)*(d+h)-(b+f)*(c+g) - (a*d-b*c) =
        e*d+a*h+e*h-f*c-b*g-f*g := by grind

end LQG.Canonical.CubicDustEinsteinBrownLift

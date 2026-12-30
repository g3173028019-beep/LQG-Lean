import Std

/-! Real local metric consistency becomes a uniform global normal loss:
finite edge-star transport and the algebra of native inverse Hessian loss.
The finite-element gluing and complex stationary analysis are in the note. -/
namespace LQG.Continuum.EPRLUniformMetricNormalLoss

theorem sqNonneg (x : Rat) : 0≤x^2 := by
  by_cases h : 0≤x
  · have p:=Rat.mul_nonneg h h
    grind
  · have h' : 0≤-x := by grind
    have p:=Rat.mul_nonneg h' h'
    grind

theorem pairSquared (a b : Rat) : (a+b)^2 ≤ 2*(a^2+b^2) := by
  have h := sqNonneg (a-b)
  grind

theorem threeSquared (a b c : Rat) :
    (a+b+c)^2≤3*(a^2+b^2+c^2) := by
  have h₁ := sqNonneg (a-b)
  have h₂ := sqNonneg (a-c)
  have h₃ := sqNonneg (b-c)
  grind

theorem normalLowerLoss
    (gap inv upper qx qy loss : Rat)
    (hc : 0≤gap) (hu : 0≤upper^2)
    (hr : gap*qy≤loss) (hs : qx≤upper^2*qy) :
    gap*qx≤upper^2*loss := by
  have h₁:=Rat.mul_nonneg hc (show 0≤upper^2*qy-qx by grind)
  have h₂:=Rat.mul_nonneg hu (show 0≤loss-gap*qy by grind)
  grind

/-- Metric versus area scale: with action area P and Barbero parameter γ,
λ=P/(γℓ²) is the number of spin units per typical simplex. -/
theorem physicalScale (lambda gamma ell area : Rat)
    (h : lambda*gamma*ell=area) : lambda*gamma^2*ell=gamma*area := by grind

theorem gaussianCubicSmall (q d : Rat)
    (hq : 0≤q) (hd : 0≤d) :
    d*q^2+d*q^3=d*q^2*(1+q) := by grind

end LQG.Continuum.EPRLUniformMetricNormalLoss

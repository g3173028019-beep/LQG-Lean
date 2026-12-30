import Std

namespace LQG.Canonical.CubicDustSymplecticSampling

/-- Coefficient of a∧da on the three log-area directions for
aᵢ=bᵢ ∂ᵢH. The zᵢ arguments are ∂ᵢH ∂ⱼ∂ₖH in cyclic order. -/
def areaPfaff (b₁ b₂ b₃ z₁ z₂ z₃ : Rat) : Rat :=
  b₁*(b₃-b₂)*z₁ + b₂*(b₁-b₃)*z₂ + b₃*(b₂-b₁)*z₃

/-- Homogeneous-dust mass has one all-plus exponential with coefficient
q₀, and three terms reversing the sign of one logarithmic area. -/
theorem oppositeDerivatives (q₀ q₁ q₂ q₃ : Rat) :
    (q₀+q₁+q₂+q₃-2*q₁)*(q₀+q₁+q₂+q₃-2*q₂-2*q₃) =
      q₀^2-(q₂+q₃-q₁)^2 := by grind

/-- In the Frobenius obstruction the entire cosmological constant
contribution cancels identically, not only to leading order. -/
theorem removeConstant (b₁ b₂ b₃ c t₁ t₂ t₃ : Rat) :
    areaPfaff b₁ b₂ b₃ (c^2-t₁^2) (c^2-t₂^2) (c^2-t₃^2) =
      -areaPfaff b₁ b₂ b₃ (t₁^2) (t₂^2) (t₃^2) := by
  unfold areaPfaff
  grind

/-- For physical link angles (3u,2u,u), the three kinetic coefficients
are (2,3,6)u²/β², giving these exact area-Hessian factors. -/
theorem shearProducts (w : Rat) :
    (3*w+6*w-2*w)^2=49*w^2 ∧ (6*w+2*w-3*w)^2=25*w^2 ∧
    (2*w+3*w-6*w)^2=w^2 := by grind

/-- Rectangular sinc transports give differences (−3,8,−5)u²/24.
This is the leading nonzero Pfaff coefficient (β=1, H normalized). -/
theorem sixthOrder :
    -(((-3:Rat)*49 + 8*25 + (-5)*1)/(8*24)) = -1/4 := by decide +kernel

/-- Six-dimensional Jacobian of the actual area transport; also valid
at blind angles, where the positive local inverse ceases to exist. -/
theorem measuredJacobian (s₁ s₂ s₃ : Rat) :
    (s₂*s₃)*(s₃*s₁)*(s₁*s₂)=(s₁*s₂*s₃)^2 := by grind

end LQG.Canonical.CubicDustSymplecticSampling

import Std

/-! Exact coefficients of the future observer's actual past-null front
in the original regular Einstein–Gaussian trajectories. The conformal
null flow and estimates for its graph-recovered geometry are analytic
in canonical-dust-future-null-horizon.md. -/
namespace LQG.Canonical.CubicDustFutureNullHorizon

/-- Physical radial distance coefficient includes the metric on the
emission slice, not just the material radius of the null front. -/
theorem radialSecond (iH B : Rat) :
    -iH*B/6+iH*B/2=iH*B/3 := by grind

theorem radialThird (iH C D : Rat) :
    -(iH*C)/8-iH^2*D/8+iH*C/2+iH^2*D/4 =
    3*iH*C/8+iH^2*D/8 := by grind

/-- Averaging opposite emission directions removes the third-order
spatial derivative of the Schouten term, but not electric memory. -/
theorem evenRadius (iH C D : Rat) :
    ((3*iH*C/8+iH^2*D/8)+(3*iH*C/8-iH^2*D/8))/2=
    3*iH*C/8 := by grind

/-- Subtract the measured second-order Schouten response first.
The tracefree third physical-radius contrast directly gives the
electric Weyl tensor at the future conformal boundary. -/
theorem electricContrast (h iH c₁ c₂ s₁ s₂ e₁ e₂ rho : Rat)
    (hi : h*iH=1)
    (c1 : c₁= -2*iH*s₁/3) (c2 : c₂= -2*iH*s₂/3)
    (e1 : e₁=h*s₁-rho/6) (e2 : e₂=h*s₂-rho/6) :
    3*iH*(c₁-c₂)/8= -iH^3*(e₁-e₂)/4 := by grind

/-- Radius, induced metric and intrinsic Ricci all contribute to area.
The full order-b² contribution cancels, even on curved boundaries:
tr G₂=R/(4h²). No such cancellation for the matter trace. -/
theorem areaSecond (h iH R G₂ : Rat)
    (hi : h*iH=1) (trg : G₂=iH^2*R/4) :
    -G₂/9+(G₂-G₂/3)/2-iH^2*R/18=0 := by grind

theorem areaThird (G₃ : Rat) :
    -G₃/12+(G₃-G₃/3)/2=G₃/4 := by grind

theorem areaMatter (h iH trS₃ trG₃ gρ : Rat)
    (hi : h*iH=1) (s : 2*h*trS₃=gρ)
    (v : trG₃= -2*iH*trS₃/3) :
    trG₃/4= -iH^2*gρ/12 := by grind

/-- With finite nonzero boundary density the signed leading correction
is strictly below de Sitter's limiting horizon area. -/
theorem areaUnder (Acoef iH gρ : Rat)
    (hi : iH≠0) (m : 0<gρ) (a : Acoef= -iH^2*gρ/12) :
    Acoef<0 := by
  have x : 0<iH^2 := by
    by_cases hh : iH<0
    · have p:=Rat.mul_pos (show 0< -iH by grind) (show 0< -iH by grind)
      grind
    · have q : 0<iH := by grind
      have p:=Rat.mul_pos q q
      grind
  have p:=Rat.mul_pos x m
  grind

/-- The flat-boundary pure electric family fixes the dust density and
all intrinsic curvature while remaining genuinely anisotropic. -/
theorem pureElectricPair (h iH g massScale v Sdiff Ediff radiusDiff : Rat)
    (hi : h*iH=1)
    (s : massScale*Sdiff=4*g*v)
    (e : Ediff=h*Sdiff)
    (r : radiusDiff= -iH^3*Ediff/4) :
    massScale*radiusDiff= -iH^2*g*v := by grind

#print axioms radialThird
#print axioms evenRadius
#print axioms electricContrast
#print axioms areaSecond
#print axioms areaThird
#print axioms areaMatter
#print axioms areaUnder
#print axioms pureElectricPair
end LQG.Canonical.CubicDustFutureNullHorizon

import Std.Tactic

/-! Exact finite identities behind the moving-wall scaling limit of
the original shallow exponential LQC scalar equation. The stationary
reflection coefficient concerns coefficient amplitudes, not a Born probability. -/
namespace LQG.Phenomenology.ExponentialShallowWallReflection
open Lean.Grind
variable {R : Type} [CommRing R]

/-- With ξ=e^(-a s)r and phase exp(−i ωs), both the ξ acceleration
and the frequency/velocity cross term matter. I stands for i. -/
theorem scaling_mode (I a c q w x G Gp Gpp : R) (unit : I^2= -1) :
    (q+c^2*x^2)*Gpp+c^2*x*Gp-
      ((-I*w)^2*G+2*I*a*w*x*Gp+a^2*x*Gp+a^2*x^2*Gpp)
      =(q+(c^2-a^2)*x^2)*Gpp+(c^2-a^2-2*I*a*w)*x*Gp+w^2*G := by grind

/-- Gauge by cosh(z)^(iℓ) and use 1−tanh²=sech². -/
theorem ferrers_potential (I ℓ t S ω0 κ2 : R)
    (hi : I^2= -1) (hu : t^2+S=1) (hk : κ2=ω0+ℓ^2) :
    I*ℓ*S+(I*ℓ)^2*t^2-2*(I*ℓ)^2*t^2+ω0=
      κ2+(I*ℓ)*(1+I*ℓ)*S := by grind

/-- Both laboratory-frequency shifts use the physical subcharacteristic
factor. The positive outgoing branch is blueshifted as t increases. -/
theorem lab_doppler (a c ω m p : R)
    (hm : (c+a)*m=ω) (hp : (c-a)*p=ω) :
    (c+a)*(ω-a*m)=c*ω ∧ (c-a)*(ω+a*p)=c*ω := by grind

/-- The Gamma-modulus factors reduce to m tanh(πp)/(p tanh(πm));
S,C denote the corresponding positive hyperbolic functions. -/
theorem gamma_ratio_reduce (μ ν Sp Cp Sm Cm ratio : R)
    (h : ratio*ν*Cp*Sm=μ*Sp*Cm) :
    ratio*(ν*Sm)*Cp=(μ*Sp)*Cm := by grind

/-- The leading drop in the low-frequency *squared amplitude*
uses p²−m²=ac ω²/(c²−a²)², not a guessed Doppler shift at zero. -/
theorem ir_reflection_coefficient (a c ω m p : R)
    (hp : 2*(c-a)*p=ω) (hm : 2*(c+a)*m=ω) :
    4*(c^2-a^2)^2*(p^2-m^2)=4*a*c*ω^2 := by
  calc
    _ = (c+a)^2*(2*(c-a)*p)^2-(c-a)^2*(2*(c+a)*m)^2 := by grind
    _ = _ := by rw [hp,hm]; grind

/-- Exact derivative identity for the regular static wall solution
arsinh(s ξ/√q), expressed with y'=1/Z after rescaling. -/
theorem static_wall_ode (Z X Gp Gpp : R)
    (hp : Z*Gp=1) (hpp : Z^3*Gpp= -X) :
    Z*(Z^2*Gpp+X*Gp)=0 := by grind

end LQG.Phenomenology.ExponentialShallowWallReflection

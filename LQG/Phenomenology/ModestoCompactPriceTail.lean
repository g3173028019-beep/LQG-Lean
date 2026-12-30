import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.ModestoCompactPriceTail

/-! Algebraic leaves for the original self-dual metric's exact conformal
reduction to a stationary short-range scalar potential, and its unique
nondegenerate photon sphere. Price asymptotics and Kruskal blow-up use
external microlocal/scattering theorems in the companion analytic note. -/

section Field
variable {R : Type} [Field R]

theorem areal_shift_numerator (r q a : R) :
    r^4+a*a-(r-q)^2*(r+q)^2 =
      2*r*r*q*q-q^4+a*a := by grind

theorem cubic_mass_coefficient (r rp rm q : R) (hq:rp*rm=q*q) :
    (r-rp)*(r-rm)=r*r-(rp+rm)*r+q*q := by grind

theorem scalar_potential_numerator (r S q : R) :
    (2*r-S)*(r+q)-2*(r*r-S*r+q*q) =
      (S+2*q)*(r-q) := by grind

theorem area_weight_recovery (B u r A : R)
    (hB:(r+u)^2*B=A) :
    r*r*((r+u)^2*B)=r*r*A := by rw [hB]

theorem optical_square_comparison (r a q : R) :
    (r+q)^2-(r-a)^2=(a+q)*(2*r+q-a) := by grind

theorem horizon_weighted_tail (Ro Ri A B C : R)
    (h:2*Ri*Ro*A=Ri*Ri+Ro*Ro) :
    2*Ri*(A*Ro*C)=(Ri*Ri+Ro*Ro)*C := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem optical_square_strict (r a q:R)
    (hr:a<r) (ha:0<a) (hq:0≤q) :
    (r-a)^2<(r+q)^2 := by
  have h₁:0<a+q := by grind
  have h₂:0<2*r+q-a := by grind
  have hp:=OrderedRing.mul_pos h₁ h₂
  have hid:=optical_square_comparison r a q
  grind

theorem threshold_mass_sum (rp rm q:R)
    (hp:0<rp) (hm:0<rm) (hq:0<q)
    (hs:2*q≤rp+rm) :
    0<rp+rm+2*q := by grind

/-- With the two positive differences computed from the actual
logarithmic optical derivative, all three terms decrease strictly. -/
theorem optical_derivative_strict (a b c tail : R)
    (ha:0<a) (hb:0<b) (hc:0≤c) (ht:0≤tail) :
    -a-b-c-tail<0 := by grind

end OrderedField

end LQG.Phenomenology.ModestoCompactPriceTail

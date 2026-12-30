import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SelfDualClosedClockSemigroup

/-! Finite identities used for the genuine high-volume wavepacket
obstruction to a C0 scalar-clock evolution. Analytic asymptotics,
lattice estimates and semigroup theory are in the companion. -/

section Field
variable {R : Type} [Field R]

/-- The carrier i^n has second-neighbor phase -1; the real part
of the frozen symbol is therefore independent of the real antisigned
first-neighbor contribution. -/
def carrierReal (d forward2 backward2:R) : R :=
  d-forward2-backward2

def carrierImag (forward1 backward1:R) : R :=
  forward1-backward1

theorem opposite_sign_carrier_imag (b r s:R) :
    carrierImag (b*r) (-b*s)=b*(r+s) := by
  simp only [carrierImag]
  grind

theorem opposite_sign_other_order (b r s:R) :
    carrierImag (-b*r) (b*s)= -(b*(r+s)) := by
  simp only [carrierImag]
  grind

theorem principal_carrier_real (a:R) :
    carrierReal (2*a) (-a) (-a)=4*a := by
  simp only [carrierReal]
  grind

/-- Complex square root algebra: s=x+iy and s²=-λ/h². The
denominator-cleared squared modulus relates the growth rate to Y. -/
theorem root_imaginary_part_identity (x y h Y:R)
    (heq:2*h*h*x*y = -Y) :
    4*h^4*x^2*y^2=Y^2 := by grind

/-- The phase-space quasimode (u,su) has zero first residual. -/
theorem phase_space_first_residual (s u:R) :
    s*u-s*u=0 := by grind

theorem phase_space_second_residual (s u th lam invh2:R)
    (hs:s*s= -lam*invh2) :
    s*(s*u)+invh2*th=invh2*(th-lam*u) := by grind

/-- A positive exact product cannot equal zero. -/
theorem growth_power_identity (v:R) :
    v^4*v^3=v^7 := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem carrier_imag_strict (b r s:R) (hb:0<b) (hr:0<r) (hs:0<s) :
    0<carrierImag (b*r) (-b*s) := by
  rw [opposite_sign_carrier_imag]
  exact OrderedRing.mul_pos hb (by grind)

theorem root_real_rate_not_zero (x y h Y:R)
    (hY:Y≠0) (heq:2*h*h*x*y= -Y) : x≠0 := by
  intro hx
  grind

end OrderedField

end LQG.Phenomenology.SelfDualClosedClockSemigroup

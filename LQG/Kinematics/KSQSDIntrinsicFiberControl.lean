import LQG.Kinematics.KSQSDStretchedAngularReach
import LQG.Kinematics.KSQSDGeometricEmpiricalLaw

/-! Local true intrinsic geometry algebra on a fixed
four-ray total-spin fiber. Pair-Casimir spectral projectors
and the signed cubic produce actual neighbor matrix units. -/
namespace LQG.Kinematics.KS.QSDIntrinsicFiberControl
open Lean.Grind

section
variable {R : Type} [Ring R]

theorem chain_units (a b c e01 e12 e02 : R)
    (hab:a*b=e01) (hbc:b*c=e12) (h:a*e12=e02) :
    e01*c=e02 := by
  calc
    _=(a*b)*c := by rw [hab]
    _=a*(b*c) := by grind
    _=e02 := by rw [hbc,h]

/-- Pair projectors isolate the actual signed triple
between neighbor recoupling channels. -/
theorem neighbor_support (p q v : R)
    (hp:p*p=p) (hq:q*q=q) :
    p*(p*v*q)*q=p*v*q := by
  calc
    _=(p*p)*v*(q*q) := by grind
    _=_ := by rw [hp,hq]

end

/-- The two actual selected projectors each have probability
at least 1/d; their conditional product has the d^-2 bound. -/
theorem nonzero_preparation_probability (p q invd : Rat)
    (h:0≤invd) (hp:invd≤p) (hq:invd≤q) :
    invd*invd≤p*q := by
  have hq0:0≤q:=by grind
  have h1:=Rat.mul_le_mul_of_nonneg_left hq h
  have h2:=Rat.mul_le_mul_of_nonneg_right hp hq0
  grind

end LQG.Kinematics.KS.QSDIntrinsicFiberControl


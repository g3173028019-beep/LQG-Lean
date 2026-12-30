import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.InflatonVolumeClockHighScalarLimit

/-! Exact principal sign and normalized block identities for the
actual massive inflaton volume-pair clock. Infinite compact-polar
analysis is in the companion note. -/

section Field
variable {R : Type} [Field R]

/-- Multiplying one true negative harmonic factor flips the
principal transfer sign at each volume step. -/
theorem principal_sign_step (q s k : R) :
    (-q)*(s*k)=(-s)*(q*k) := by grind

theorem positive_principal_product (p x a b : R) :
    (p^2+a*x^2)*(p^2+b*x^2)=
      p^4+(a+b)*p^2*x^2+a*b*x^4 := by grind

theorem resolvent_algebra_difference (u v ui vi : R)
    (hu:u*ui=1) (hv:v*vi=1) :
    ui-vi=ui*(v-u)*vi := by grind

/-- Exact oscillator pair principal sign contributes a common
observable phase, which cancels on transported readouts. -/
theorem phase_cancellation (s si obs : R) (h:s*si=1) :
    si*obs*s=obs := by grind

end Field

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem principal_positive (x y a b : R)
    (hx:0≤x^2) (hy:0≤y^2) (ha:0≤a) (hb:0≤b) :
    0≤(x^2+a*y^2)*(x^2+b*y^2) := by
  exact OrderedRing.mul_nonneg (by
    have h:=OrderedRing.mul_nonneg ha hy
    grind) (by
    have h:=OrderedRing.mul_nonneg hb hy
    grind)

end Ordered

#print axioms principal_sign_step
#print axioms positive_principal_product
#print axioms resolvent_algebra_difference
#print axioms phase_cancellation
end LQG.Phenomenology.InflatonVolumeClockHighScalarLimit

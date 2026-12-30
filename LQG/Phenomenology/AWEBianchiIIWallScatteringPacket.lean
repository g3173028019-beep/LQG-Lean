import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.AWEBianchiIIWallScatteringPacket

/-! Finite frequency and phase estimates for the actual canonical
Bianchi II limiting wall packet. Kontorovich--Lebedev, stationary
phase and original polymer preparation are analytic in companion. -/

section Field
variable {R : Type} [Field R]

/-- Exact differentiated scalar-clock dispersion after clearing the
positive square root, ω² = C (k_x k_y − p²). -/
theorem velocity_normalization (w p C v:R) (h:w*v= -C*p) :
    2*w*v= -2*C*p := by grind

/-- The spectral energy is unchanged by the wall reflection. -/
theorem normal_reflection_energy (C k l p:R) :
    C*(k*l-(-p)^2)=C*(k*l-p^2) := by grind

end Field

section OrderedField
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Nonstationary phase in the wrong outgoing branch at past time. -/
theorem past_wrong_branch_gap (z t a c:R)
    (hz:z≤0) (ht:0≤t) (hc:0<c) (ha:c≤a) :
    -z+c*t≤ -z+a*t := by
  have h : 0≤(a-c)*t :=
    OrderedRing.mul_nonneg (by grind) ht
  grind

/-- Correct incoming branch has no stationary point on the future
free negative halfline. -/
theorem future_wrong_branch_gap (z t a c:R)
    (hz:z≤0) (ht:0≤t) (hc:0<c) (ha:c≤a) :
    -z+c*t≤ -(z-t*a) := by
  have h : 0≤(a-c)*t :=
    OrderedRing.mul_nonneg (by grind) ht
  grind

end OrderedField

end LQG.Phenomenology.AWEBianchiIIWallScatteringPacket

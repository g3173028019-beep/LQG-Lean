import Std

/-! # Broad, positive-frequency wall inspection and the negative tower
For true broad k=Kq profiles the physical Hubble observable does not
approach a sign involution: the negative-gravity tower is an entire
orthogonal sheet in the glancing limit.  Its exact leakage is sech²(πt)
in a Mellin channel. The scalar spectral projector is not replaced by a
kinematic sign or by an all-real scalar momentum. Physical operator
limit and arcsine/half-Cauchy readouts: tr-broad-wall-observables.md. -/
namespace LQG.Phenomenology.TRBroadWallReadout
open Lean.Grind Std
variable {R:Type} [Field R]

/-- Positive mode c cos−s sin on the exterior; negative mode C cos+S
sin on the interior, reflected into the same wall chart. The actual
quantization πa/2=β−π/2 mod π gives the same Kelvin phase, with only
an immaterial tower-wide sign. Factors here are multiplied by √2. -/
theorem calibrated_tower_phase (c s C S e:R) (hc:C=e*s) (hs:S= -e*c) :
    C-S=e*(c+s) ∧ C+S=e*(s-c) := by grind

/-- Matrix of the full sign multiplier on the two Mellin sheets,
before division by C=cosh(πt). The complex components are recorded
in their true real/imag order; the physical sheet is the first pair. -/
def full (S:R) (a b c d:R) :=
  (-S*a+d,-S*b-c,-b+S*c,a+S*d)
def norm2 (a b:R) := a^2+b^2

theorem full_sign (S C a b c d:R) (h:C^2-S^2=1) :
    let m:=full S a b c d
    full S m.1 m.2.1 m.2.2.1 m.2.2.2 =
       (C^2*a,C^2*b,C^2*c,C^2*d) ∧
    norm2 m.1 m.2.1+norm2 m.2.2.1 m.2.2.2 =
       C^2*(norm2 a b+norm2 c d) := by
  simp [full,norm2]; grind

/-- On a pure positive input the lost squared norm is EXACTLY the
unscaled input norm before restoring 1/C². Thus compressing the sign
loses norm, unlike squaring the full sign before compressing. -/
theorem physical_loss (S C a b:R) (h:C^2-S^2=1) :
    let m:=full S a b 0 0
    C^2*norm2 a b - norm2 m.1 m.2.1 = norm2 a b ∧
    norm2 m.2.2.1 m.2.2.2 = norm2 a b := by
  simp [full,norm2]; grind

/-- The rescaled Cauchy half-law is invariant under Kelvin inversion
including its Jacobian, not just at ±1. The arcsine Jacobian identity
uses y=−tanh(πt), slope=π sech²(πt) with π convention divided out. -/
theorem normalized_readouts (x u y C S slope:R)
    (inv:x*u=1) (hyp:C^2-S^2=1)
    (level:C*y= -S) (jac:C^2*slope=1) :
    u^2*(1+x^2)=1+u^2 ∧ C^2*(1-y^2)=1 ∧
    (1-y^2)=slope := by grind
end LQG.Phenomenology.TRBroadWallReadout
#print axioms LQG.Phenomenology.TRBroadWallReadout.calibrated_tower_phase
#print axioms LQG.Phenomenology.TRBroadWallReadout.full_sign
#print axioms LQG.Phenomenology.TRBroadWallReadout.physical_loss
#print axioms LQG.Phenomenology.TRBroadWallReadout.normalized_readouts

import Std

/-! # Genuine scalar-frequency law of the one completely mismatched preparation
Normalizability is not finite mean original volume or finite scalar-energy
variance. Bind both independently calibrated norm factors, the true UV
weight (continuum dk vs genuine tower spacing 2), and all three threshold
exponents. tr-mismatch-clock-readout.md gives the original infinite-tape
and Bessel/Γ identifications, separate from this exact kernel component. -/
namespace LQG.Phenomenology.TRMismatchClock
open Lean.Grind Std
variable {R:Type} [Field R] [IsCharP R 0]

/-- From ∥q∥²=2B(a,2d−1)/Γ(d)² and q=(2Γ(a)/Γ(a+d))·h.
A mismatch normalization error would change the measured continuum tail. -/
theorem original_norm (A H G B normQ normH:R)
    (hA:A≠0) (hG:G≠0) (hH:H≠0)
    (nq:G^2*normQ=2*B) (scale:H^2*normQ=4*A^2*normH):
    2*A^2*G^2*normH=H^2*B := by grind

/-- The Cauchy tower pairing gives a raw spectral prefactor
H²G² sin²(πd)/(4π²A²); division by the true norm and reflection
give G²/(2 Γ(1−d)² B), independently of k. -/
theorem measured_scalar_weight (A H G J B pi sine N C:R)
    (hA:A≠0) (hH:H≠0) (hG:G≠0) (hP:pi≠0)
    (norm:2*A^2*G^2*N=H^2*B)
    (density:4*pi^2*A^2*N*C=H^2*G^2*sine^2)
    (reflection:G*J*sine=pi) :
    2*J^2*B*C=G^2 := by grind

/-- The large-j negative mass is 4 C₀ j^(1−4d), whereas the
positive continuum has density C₀ 2^(4d) k^(1−4d): accounting
for its actual spacing TWO makes both integrated tails agree. -/
theorem ultraviolet_matching (A H G J B N leading C:R)
    (hA:A≠0) (hH:H≠0) (hG:G≠0) (hj:J≠0) (hn:N≠0)
    (norm:2*A^2*G^2*N=H^2*B) (discrete:N*A^2*J^2*leading=H^2)
    (continuous:2*J^2*B*C=G^2) :
    leading=4*C := by grind

section Order
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- THREE independent tail thresholds: positive scalar frequency;
the original |v| wall; the independent original GR carrier. -/
theorem moment_thresholds (p a d:R) :
    (p+1-4*d < -1 ↔ p<4*d-2) ∧
    (p-2*d < -1 ↔ p<2*d-1) ∧
    (p-2*a-1 < -1 ↔ p<2*a) := by grind

/-- Every exactly differentiating state has infinite first geometric
volume and infinite second scalar moment throughout its parameter range. -/
theorem not_low_noise (a b d:R) (ha:0<a) (hb:b≤2) (h:2*d=b-a)
    (normal:1<2*d) : 0<4*d-2 ∧ 4*d-2<2 ∧ 0<2*d-1 ∧ 2*d-1<1 := by grind
end Order
end LQG.Phenomenology.TRMismatchClock
#print axioms LQG.Phenomenology.TRMismatchClock.measured_scalar_weight
#print axioms LQG.Phenomenology.TRMismatchClock.ultraviolet_matching
#print axioms LQG.Phenomenology.TRMismatchClock.moment_thresholds
#print axioms LQG.Phenomenology.TRMismatchClock.not_low_noise

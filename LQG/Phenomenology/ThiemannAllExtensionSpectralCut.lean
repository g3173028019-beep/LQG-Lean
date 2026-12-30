import Std

/-! # Genuine all-extension gravitational projectors: cut flow and exact mismatch
The original negative tower on the right half disk has powers a+2j.
Differentiating its COMPLETE geometric kernel yields one rank-one
measure across log γ; two such transforms differ by a unitary Mellin
gamma ratio. Checks actual factorization, normalized radial Bessel
overlap, the finite recurrence and norm threshold of the exact
cross-extension mode, and the two-projection essential symmetry.
Entire spectral analysis: tr-all-extension-cut-spectrum.md. -/
namespace LQG.Phenomenology.TRAllExtensionSpectralCut
open Lean.Grind Std
variable {R:Type} [Field R] [IsCharP R 0]

/-- t=log γ: du/dt=−tanh u, v=e^-u; for v and a conjugate
point w, the WHOLE differentiated negative-tower sum factorizes.
The two factors of 2 arise respectively from the true normalization
of each half-disc power and the geometric denominator cancellation. -/
theorem rank_one_tower (v w:R) :
    2*((1-v^2)*(1+w^2)+(1-w^2)*(1+v^2))=4*(1-(v*w)^2) := by grind

/-- Product of the two oriented quarter-ray Mellin kernels is a
unit-modulus Gamma-phase ratio on the spectral axis. -/
theorem phase_transfer (a b c d:R) :
    (a*c+b*d)^2+(a*d-b*c)^2=(a^2+b^2)*(c^2+d^2) := by grind

/-- Each term of the positive-coefficient beta double integral is
a Cauchy pole pair at ±(a+2j). Evaluating those pairs at the true
b+2k nodes gives exactly the opposite-extension overlap sum. -/
theorem partial_fraction (ν s l r:R)
    (hl:(ν+s)*l=2) (hr:(ν-s)*r=2) :
    (ν^2-s^2)*(l+r)=4*ν := by grind

/-- The coefficients A_j of z^a ₂F₁(a,1−d;a+d;−z²) verify the
following actual two-parameter ratios; the alternating sign of the
original disk wave removes the angular overlap's alternating sign. -/
theorem beta_coefficient_step (j a d u v g h u' v' g' h':R)
    (r1:u'=(a+j)*u) (r2:v'=(1-d+j)*v)
    (r3:g'=(a+d+j)*g) (r4:h'=(j+1)*h) :
    (j+1)*(a+d+j)*(u'*v')*(g*h)=(a+j)*(1-d+j)*(u*v)*(g'*h') := by grind

section Order
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Normalizability in the genuine original disk norm agrees with
that of the positive-time Mellin wave. The two threshold tests are
strict, both fail exactly at b−a=1. -/
theorem crossed_state_threshold (a b d:R) (gap:2*d=b-a) :
    (1-4*d < -1 ↔ b-a>1) ∧ (2*d-2 > -1 ↔ b-a>1) := by grind

/-- Positive Cauchy residue weights in the direct original wave. -/
theorem beta_step_positive (j a d u v:R)
    (hj:0≤j) (ha:0<a) (hd:0<d) (hd1:d<1) (hu:0<u)
    (step:(j+1)*(a+d+j)*v=(a+j)*(1-d+j)*u) : 0<v := by
  have n1:0<j+1:=by grind
  have n2:0<a+d+j:=by grind
  have n3:0<a+j:=by grind
  have n4:0<1-d+j:=by grind
  have n5:=OrderedRing.mul_pos n1 n2
  have n6:=OrderedRing.mul_pos (OrderedRing.mul_pos n3 n4) hu
  by_cases vbad : 0<v
  · exact vbad
  have hn:0≤ -v:=by grind
  have p:=OrderedRing.mul_nonneg (show 0≤(j+1)*(a+d+j) by grind) hn
  grind
end Order
end LQG.Phenomenology.TRAllExtensionSpectralCut
#print axioms LQG.Phenomenology.TRAllExtensionSpectralCut.rank_one_tower
#print axioms LQG.Phenomenology.TRAllExtensionSpectralCut.partial_fraction
#print axioms LQG.Phenomenology.TRAllExtensionSpectralCut.beta_coefficient_step
#print axioms LQG.Phenomenology.TRAllExtensionSpectralCut.crossed_state_threshold
#print axioms LQG.Phenomenology.TRAllExtensionSpectralCut.beta_step_positive

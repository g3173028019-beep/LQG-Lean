import Std
/-! Normalization for transferring a true original gravitational bound
vector into another extension's scalar-frequency continuum. Wronskian,
Stone, and limiting integrals are specified in the accompanying note. -/
namespace LQG.Phenomenology.TRExtensionTransfer
open Std Lean.Grind
variable {R:Type} [Field R]

/-- Real part after multiplying the relative boundary phase with the
Bessel overlap. t=tanh, S=sinh, C=cosh, a=sin(wb), d=cos(wb). -/
theorem wronskian_factor (s c t S C a d:R)(h:t*C=S) :
  (s*t)*(a*C)-(c*(-d*S))=S*(s*a+c*d) := by grind

theorem tower_telescoper (a b:R) :
    (a+b)*(a+b)-(a-b)*(a-b)=4*a*b ∧
    (a-b)*(a+b)=a*a-b*b := by constructor <;> grind

/-- In the attractive second theory a true shallow tape mode captures
4ar/(r+a)²; the remainder is exactly the positive continuum, including
the zero-success matched case rather than dividing it out. -/
theorem born_partition (a r:R):
    (r+a)*(r+a)-4*a*r=(r-a)*(r-a) := by grind

/-- The only difference in the two scalar-channel densities after
mirror reflection is the scalar prefactor. No k-specific normalization
can undo the difference in the raw (unconditioned) yields. -/
theorem reflected_readout (weight: R)(d₁ d₂ yield₁ yield₂ total:R)
    (P:d₁*total=yield₁)(Q:d₂*total=yield₂):
    (d₁*weight)*yield₂=(d₂*weight)*yield₁ := by grind

/-- Relating the normalized continuum second moment to the integrated
kernel J=∫ξ²/[(ξ²+r²)(ξ²+a²)] and its derivative in r. The factors
are inverted only when the original physical norms are nonzero. -/
theorem effective_second (r a I J π:R)(rr:r≠0)(sum:r+a≠0)
    (n:4*r*(r+a)*(r+a)*I=π)(j:2*(r+a)*J=π)
    (two:(2:R)≠0):
    4*r*(r+a)*(r+a)*(J-r*r*I) = π*r*(r+2*a) := by grind

theorem survivor_cusp (c P l R₀:R)
    (normal:P≠0) (hc:2*P*R₀=c*l):
    c*l/P=2*R₀ := by
  have h: (c*l)/P*P=c*l:=Field.div_mul_cancel normal
  grind

end LQG.Phenomenology.TRExtensionTransfer
#print axioms LQG.Phenomenology.TRExtensionTransfer.wronskian_factor
#print axioms LQG.Phenomenology.TRExtensionTransfer.effective_second

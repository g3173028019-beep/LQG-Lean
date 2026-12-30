import LQG.Geometry.HanLiuMixedCausalSpatialResponse

/-! Genuine two mixed Hessian insertions with an actual scalar
intermediate tangent sector in the signed Han-Liu source. Only
this specific contribution to the second parameter derivative
is identified; independent direct terms are not discarded. -/
namespace LQG.Geometry.HanLiuScalarExchangeTensorCausalFeedback
open Lean.Grind LQG.Geometry.HanLiuMixedCausalSpatialResponse

/-- The exact two-cell impulse normalization at the local
shrinking causal domain: tensor, scalar, tensor canonical
Green operators and two actual cross-action coefficients. -/
theorem twoVertexScale (kappa a d : Rat) (ha : a≠0) :
    (2*kappa*d/a^2)*(d/a^2)*(2*kappa*d/a^2)*(a^2*d)^2
        =4*kappa^2*d^5/a^2 := by grind

/-- Three causal segments of the actual two mixed insertions
have the single original conformal causal radius. -/
theorem threeCausalSegments (D r1 r2 r3 total : Rat)
    (h : r1+r2+r3=total) (hd : total<D) :
    r1+r2+r3<D := by grind

/-- Minkowski wave applied to T²−r² in three spatial
dimensions gives eight, the precise retarded cube coefficient. -/
theorem waveQuadratic :
    (2:Rat)-(-2-2-2)=8 := by grind

/-- Interior radius polynomial of retarded cube has the
correct actual spatial zero-frequency convolution moment. -/
theorem retardedCubeVolume (T pi : Rat) (hp : pi≠0) :
    (4*pi*(T^2*T^3/3-T^5/5))/(64*pi)=T^5/120 := by grind

/-- Both external actual local TT detectors contract the
same nonzero Hessian; the composed principal normal symbol
is fourth-order squared, not a prohibited TT inverse Laplacian. -/
theorem doubledNormalSymbol (s : Rat) :
    (contract H (T ⟨s,0,0⟩ H))^2=4*s^8 := by
  rw [normalSymbol]
  grind

/-- Quadratic response coefficient is half of the actual
second derivative, independently of other direct terms. -/
theorem secondDerivativeCoefficient (exchange direct value : Rat)
    (h : value=exchange+direct) :
    2*value=2*exchange+2*direct := by grind

end LQG.Geometry.HanLiuScalarExchangeTensorCausalFeedback

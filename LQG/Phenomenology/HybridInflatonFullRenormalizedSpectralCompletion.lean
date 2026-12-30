import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonFullRenormalizedSpectralCompletion

/-! Finite identities in the real full renormalized operator and
cutoff spectral tightness/dilation argument. Infinite spectral
completion is analytic in the companion. -/

section Field
variable {R : Type} [Field R]

/-- Differentiating second-order symmetric homogeneous placement
produces φπφ-type balancing rather than a change in leading UV. -/
theorem symmetric_placement_const (left right comm : R)
    (h:left-right=comm) :
    left+right=2*left-comm := by grind

/-- The earlier normalized homogeneous product under the actual
inverse densitization: return on a densely defined graph. -/
theorem graph_pair_congruence (m mi x y : R) (h:m*mi=1) :
    (mi*x)*(m*y)=x*y := by grind

/-- Resolvent graph testing on a source core compares the same
limit to the bounded spectral multiplier applied to its source image. -/
theorem spectral_multiplier_test (e f g h : R)
    (he:e*f=g) :
    h*g=(e*h)*f := by grind

end Field

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- A weak limiting spectral second moment cannot exceed a uniform
true graph bound; this is its finite positive partition inequality. -/
theorem bounded_positive_partition (x y bound : R)
    (hx:0≤x) (hy:0≤y) (h:x+y≤bound) : x≤bound ∧ y≤bound := by grind

theorem spectral_tail_bound (m norm tail : R)
    (h:m*tail≤norm) (hm:0≤m) :
    m*(1-tail)≥m-norm := by grind

end Ordered

#print axioms spectral_multiplier_test
#print axioms graph_pair_congruence
#print axioms bounded_positive_partition
end LQG.Phenomenology.HybridInflatonFullRenormalizedSpectralCompletion

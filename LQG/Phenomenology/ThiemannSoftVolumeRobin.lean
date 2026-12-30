import Std
/-! Calibration for the emergent soft log-volume half-line. The original
positive-frequency row has limiting cosine/sine amplitudes (ξ,q) divided
by their length. The Laplace resolvent image and the rank-one bound-state
residue give independent tests of the sign of the Robin parameter. This
leaf checks their actual scalar identities; the transfer estimate and
strong-resolvent convergence are in the physical derivation, not here. -/
namespace LQG.Phenomenology.TRSoftVolumeRobin
open Std Lean.Grind
variable {R:Type} [Field R]

def wave (k q c s:R) := k*c+q*s
def slope (k q c s:R) := q*k*c-k*k*s

theorem boundary_and_ode (k q c s:R) :
    slope k q 1 0=q*wave k q 1 0 ∧
    q*k*(-k*s)-k*k*(k*c)=-(k*k)*wave k q c s := by
  unfold slope wave
  constructor <;> grind

theorem normalized_quadratures (k q c s:R)(unit:c*c+s*s=1):
    wave k q c s*wave k q c s+wave k q s (-c)*wave k q s (-c)=k*k+q*q := by
  unfold wave
  grind

/-- The Green image coefficient is unique at nonsingular negative energy.
The direct term and image have opposite normal derivatives at the wall. -/
theorem green_image_iff (μ q r:R)(nz:μ+q≠0):
    μ*(1-r)=q*(1+r) ↔ r=(μ-q)/(μ+q) := by
  have d: (μ-q)/(μ+q)*(μ+q)=μ-q:=Field.div_mul_cancel nz
  constructor <;> intro h <;> grind

/-- Direct free-kernel jump, including its normalization (2μ)^(-1). -/
theorem source_strength (μ A:R)(norm:2*μ*A=1):
    (-μ*A)-μ*A = -1 := by grind

/-- Half-line resolvent pole decomposition. For q=-b, after multiplying
the image prefactor by μ²-b², its numerator tends at μ=b to 2b. It
equals the normalized bound-mode outer-product coefficient, not b. -/
theorem pole_factorization (μ b:R)(pref:R)(measure:2*μ*pref=μ+b):
    (μ+b)*pref*(2*μ)=(μ+b)*(μ+b) ∧
    (μ-b)*(μ+b)=μ*μ-b*b := by grind

theorem bound_residue (b residual:R)(nz:b≠0)
    (h:2*b*residual=(b+b)*(b+b)) (two:(2:R)≠0):
    residual=2*b := by grind

/-- Using the actual cosine and sine Laplace integrals, the gravitational
bound vector is orthogonal to the entire continuum iff q=-b (k≠0).
The zero-frequency degeneracy cannot be divided out here. -/
theorem bound_continuum (k b q C S:R)(hk:k≠0)(d:b*b+k*k≠0)
    (cosine:(b*b+k*k)*C=b)(sine:(b*b+k*k)*S=k):
    wave k q C S=0 ↔ q= -b := by
  unfold wave
  constructor <;> intro h <;> grind

end LQG.Phenomenology.TRSoftVolumeRobin
#print axioms LQG.Phenomenology.TRSoftVolumeRobin.green_image_iff
#print axioms LQG.Phenomenology.TRSoftVolumeRobin.bound_continuum
#print axioms LQG.Phenomenology.TRSoftVolumeRobin.bound_residue

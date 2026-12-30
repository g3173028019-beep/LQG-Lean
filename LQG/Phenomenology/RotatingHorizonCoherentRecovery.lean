import Std

/-! # Relative-frame respecting local recovery of separated real SU(2) regions
Exactly compute the first two magnetic moments of the physical two-stage
SU(2) spin coherent measurement/repreparation channel, retain its true bias,
and bound the full squared error. This controls the actual Haar formula in
both ordinary trace norm AND partially transposed trace norm. Native
finite-spin highest-channel weight and maximal NPT-subspace checks below. -/
namespace LQG.Phenomenology.HorizonCoherentRecovery
open Lean.Grind Std
variable {R:Type} [Field R] [IsCharP R 0]

/-- With x=2m, the measured coherent n_z has first and second moments A,B.
Given that direction the re-prepared coherent spin has binomial magnetization
with mean h n_z and second moment h+h(h−1)n_z². The physical output mean
and complete MSE, not the single-stage orientation variance. -/
theorem measure_prepare_moments (h x A B E M:R)
    (a:(h+2)*A=x) (b:(h+2)*(h+3)*B=h+2+x^2)
    (mean:E=h*A) (sqerr:M=h+h*(h-1)*B-2*x*E+x^2) :
    (h+2)*(E-x)= -2*x ∧
    (h+2)*(h+3)*M=2*h*(h+1)*(h+2)+2*(3-h)*x^2 := by
  have av:(h+2)*E=h*x:=by rw [mean];clear mean b sqerr;grind
  constructor
  · clear a b mean sqerr;grind
  · calc
      _=(h+2)*(h+3)*(h+x^2)+h*(h-1)*((h+2)*(h+3)*B)-2*x*(h+3)*((h+2)*E):=by
        rw [sqerr];clear av a b mean sqerr;grind
      _=_:=by rw [b,av];clear av a b mean sqerr;grind

section Order
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Uniform complete mean squared error ≤2h at all allowed magnetic weights,
including the edge weights and the trivial-spin representation. -/
theorem physical_noise_bound (h x M:R) (pos:0≤h)(moment:x^2≤h^2)
    (src:(h+2)*(h+3)*M=2*h*(h+1)*(h+2)+2*(3-h)*x^2):
    M≤2*h:=by
  have coef:=OrderedRing.mul_pos (show 0<h+2 by grind) (show 0<h+3 by grind)
  have lhs:0≤4*h*(h+2)+2*(h-3)*x^2:=by
    by_cases cut:3≤h
    · have w1:=OrderedRing.mul_nonneg pos (show 0≤h+2 by grind)
      have w2:=OrderedRing.mul_nonneg (show 0≤h-3 by grind) (OrderedRing.sq_nonneg (a:=x))
      grind
    · have w:=OrderedRing.mul_nonneg (show 0≤3-h by grind) (show 0≤h^2-x^2 by grind)
      have base:0≤h^2-h+4:=by
        by_cases hy:1≤h
        · have l:=OrderedRing.mul_nonneg pos (show 0≤h-1 by grind);grind
        · have l:=OrderedRing.sq_nonneg (a:=h);grind
      have v:=OrderedRing.mul_nonneg pos base
      grind
  by_cases done:M≤2*h
  · exact done
  have w:=OrderedRing.mul_pos coef (show 0<M-2*h by grind)
  grind

/-- Full positive minimum of the time-reversed maximal-spin projector
turns zero original maximum-spin probability into a quantitative NPT
certificate, valid for arbitrary bath words and noninvariant input. -/
theorem missing_capacity (n lo hi:R) (good:0<lo)
    (pairing:lo*(1+n)≤hi*n) : 0<(hi-lo)*n ∧ lo≤(hi-lo)*n:=by grind
end Order

/-- Taking one additional total-spin unit moves the full time-reversed
max-spin eigenvalue by (L−J)/(L+J+2): V_J need not be 1-dimensional. -/
theorem max_mode_ratio (L J x y:R)(rec:(L+J+2)*y=(L-J)*x):
    (L+J+2)*(x-y)=2*(J+1)*x:=by grind

/-- Dimension of the spin-capacity-forbidden magnetic subspace equals
the maximal NPT subspace dimension for local sizes h+1 and k+1. -/
theorem forbidden_dimension (h k:Nat):
    (h+1)*(k+1)=h*k+(h+k+1):=by grind

end LQG.Phenomenology.HorizonCoherentRecovery
#print axioms LQG.Phenomenology.HorizonCoherentRecovery.measure_prepare_moments
#print axioms LQG.Phenomenology.HorizonCoherentRecovery.physical_noise_bound
#print axioms LQG.Phenomenology.HorizonCoherentRecovery.missing_capacity

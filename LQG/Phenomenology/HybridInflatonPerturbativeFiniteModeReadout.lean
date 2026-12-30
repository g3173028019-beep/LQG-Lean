import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonPerturbativeFiniteModeReadout
/-! Algebra of the true traced high-pair contribution and normalized
finite-resolution source readout. The infinite sum and positivity
as actual operators are in the companion analytic derivation. -/

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem perturbative_norm_expansion
    (n0 n01 n1 k lam den : R)
    (h:den=n0+2*lam*n01+lam^2*n1+lam^2*k) :
    den-n0-2*lam*n01=lam^2*(n1+k) := by grind

theorem observed_numerator_expansion
    (r0 r01 r1 k lam num : R)
    (h:num=r0+2*lam*r01+lam^2*r1+lam^2*k) :
    num-r0-2*lam*r01=lam^2*(r1+k) := by grind

theorem exact_ratio_linear_numerator
    (n0 n01 n1 k r0 r01 r1 kE lam den num : R)
    (hd:den=n0+2*lam*n01+lam^2*(n1+k))
    (hn:num=r0+2*lam*r01+lam^2*(r1+kE)) :
    n0*num-r0*den =
      2*lam*(n0*r01-r0*n01)
       +lam^2*(n0*(r1+kE)-r0*(n1+k)) := by grind

theorem derivative_independent_of_high_tail
    (n0 ni n01 r01 E0 r0 d : R)
    (hi:n0*ni=1) (he:E0*n0=r0)
    (hd:d=2*ni*(r01-E0*n01)) :
    n0^2*d=2*(n0*r01-r0*n01) := by grind

theorem trace_convex_weights
    (n k lam d di : R)
    (hd:d=n+lam^2*k) (hi:d*di=1) :
    n*di+lam^2*k*di=1 := by grind

theorem actual_rank_one_mixed_square
    (a b c ai bi ci wi : R) :
    (a*wi+b*wi^2+c*wi^3)*(ai*wi+bi*wi^2+ci*wi^3)
      =a*ai*wi^2+(a*bi+b*ai)*wi^3
       +(a*ci+b*bi+c*ai)*wi^4+(b*ci+c*bi)*wi^5+c*ci*wi^6 := by grind

theorem original_perturbation_joint_scale
    (eps lam cutoff scale : R)
    (h:lam=eps^2) (hc:scale=lam^2*cutoff) :
    scale=eps^4*cutoff := by grind

theorem normalized_success_weight
    (n k lam b bi fail : R)
    (hb:b*bi=1) (hf:fail=1-bi^2*(n+lam^2*k)) :
    fail+bi^2*n+bi^2*lam^2*k=1 := by grind

end Field

#print axioms exact_ratio_linear_numerator
#print axioms actual_rank_one_mixed_square
#print axioms original_perturbation_joint_scale
end LQG.Phenomenology.HybridInflatonPerturbativeFiniteModeReadout

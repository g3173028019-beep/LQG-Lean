import Std

/-! Finite exact algebra for the actual standard LQC flat massless-scalar
negative-Lambda periodic background and minimal scalar Floquet amplification.
The continuous Prüfer and monodromy arguments are in the paired note. -/
namespace LQG.Phenomenology.StandardLQCCyclicPerturbationFloquet
open Std Lean.Grind

-- y=a^6, rho=(A-L*y)/y: multiply the Friedmann polynomial by rho_c*y².
theorem cyclic_density_factor (A L rc y : Rat) :
    (A-L*y)*(rc*y-(A-L*y))=(A-L*y)*((rc+L)*y-A) := by grind

-- For y=m-d cos θ and sin²θ+cos²θ=1, the two-turning-point
-- volume polynomial is precisely the harmonic oscillator square.
theorem cyclic_harmonic_root (m d c s : Rat) (h:c*c+s*s=1) :
    (m-d*c-(m-d))*((m+d)-(m-d*c))=d*d*s*s := by grind

theorem recollapse_density_zero (A L y : Rat) (h:L*y=A) :
    A-L*y=0 := by grind

theorem bounce_density_critical (A L rc y : Rat) (h:(L+rc)*y=A) :
    A-L*y=rc*y := by grind

-- q'=k z, z'=-k q-2 w z. This is the numerator in the actual
-- Prüfer-angle derivative, before division by q²+z².
theorem physical_prufer_angle (q z k w : Rat) :
    z*(k*z)-q*(-k*q-2*w*z)=k*(q*q+z*z)+2*w*q*z := by grind

-- Half transfer A=[[a,b],[c,d]], with unit determinant.
-- Reflection J A^{-1} J=[[d,b],[c,a]] gives the full-period trace.
theorem reflected_transfer_trace (a b c d : Rat) :
    (d*a+b*c)+(c*b+a*d)=2*(a*d+b*c) := by grind

theorem trace_as_negative_gap (a b c d : Rat) (h:a*d-b*c=1) :
    (d*a+b*c)+(c*b+a*d)=4*a*d-2 := by grind

theorem reflected_transfer_det (a b c d : Rat) (h:a*d-b*c=1) :
    (d*a+b*c)*(c*b+a*d)-(d*b+b*d)*(c*a+a*c)=1 := by grind

theorem strict_negative_trace (a b c d : Rat)
    (h:a*d-b*c=1) (ha:0<a) (hd:d<0) :
    (d*a+b*c)+(c*b+a*d)< -2 := by
  have hn : 0< -d := by grind
  have hp := OrderedRing.mul_pos ha hn
  have ht := trace_as_negative_gap a b c d h
  rw [ht]
  grind

theorem reciprocal_characteristic (T r s : Rat)
    (hs:r+s=T) (hp:r*s=1) (X : Rat) :
    (X-r)*(X-s)=X*X-T*X+1 := by grind

-- No complex canonical mode proportional to one real phase-space
-- eigenvector can have the nonzero quantum symplectic normalization.
theorem real_line_wronskian_zero (q p a b : Rat) :
    (a*q)*(b*p)-(b*q)*(a*p)=0 := by grind

end LQG.Phenomenology.StandardLQCCyclicPerturbationFloquet
#print axioms LQG.Phenomenology.StandardLQCCyclicPerturbationFloquet.physical_prufer_angle
#print axioms LQG.Phenomenology.StandardLQCCyclicPerturbationFloquet.reflected_transfer_det
#print axioms LQG.Phenomenology.StandardLQCCyclicPerturbationFloquet.strict_negative_trace

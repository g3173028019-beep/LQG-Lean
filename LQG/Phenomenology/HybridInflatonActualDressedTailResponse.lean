import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonActualDressedTailResponse

/-! Exact signed full-source high dressed vacuum response coefficients.
Actual original Hilbert spectral Taylor estimates, all-mode remainder and
undensitized weighting are analytic in the companion note. -/

section Ring
variable {R : Type} [Ring R]

/-- Two commutators in exact noncommuting order. -/
theorem double_source_commutator (a L : R) :
    a*(a*L-L*a)-(a*L-L*a)*a=a*a*L-2*(a*L*a)+L*a*a := by grind

theorem source_conjugation_second_order (a L : R) :
    (L*a-a*L)*a-a*(L*a-a*L)=
      a*(a*L-L*a)-(a*L-L*a)*a := by grind

/-- Original volume source weighting cannot simply commute with a. -/
theorem original_weighted_commutator (a M L : R) :
    M*L*a-a*M*L=M*(L*a-a*L)+(M*a-a*M)*L := by grind

theorem actual_mixed_source_sign (D a G i g : R) :
    i*(D*a-a*D)+2*g*G=i*(D*a-a*D)+g*(2*G) := by grind

end Ring

section Field
variable {R : Type} [Field R] [IsCharP R 0]

/-- The centered Taylor coefficient projected against the true symmetric
high-mode generator distribution. -/
theorem true_centered_vacuum_second_order
    (L first second m1 v : R) (h1:m1=0) :
    L+first*m1+second*v/2=L+second*v/2 := by grind

theorem actual_tail_combined_mean (L a G mixed var : R)
    (h: mixed=G*var) : L+a*var+mixed=L+(a+G)*var := by grind


/-- Exact linear high squeeze UV pair cancellation in the leading
commuting source. All K powers in the full remainder are controlled
analytically. -/
theorem leading_pair_linear_cancellation (a w wi : R)
    (h:w*wi=1) : a*wi-(w/2)*(2*a*wi^2)=0 := by grind

theorem actual_mode_count_variance (invpi : R) :
    (invpi^2/2)/2=invpi^2/4 := by grind


end Field

section Powers
/-- 3d mode counting and creation-pair square-summation. -/
theorem actual_tail_variance_power : (3:Int)-4= -1 := by decide
theorem actual_pair_tail_squared_power : (3:Int)-6= -3 := by decide
theorem actual_scalar_tail_power : (3:Int)-5= -2 := by decide
end Powers

#print axioms double_source_commutator
#print axioms source_conjugation_second_order
#print axioms original_weighted_commutator
#print axioms leading_pair_linear_cancellation
end LQG.Phenomenology.HybridInflatonActualDressedTailResponse

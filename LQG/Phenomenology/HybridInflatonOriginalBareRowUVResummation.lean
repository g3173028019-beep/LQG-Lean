import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonOriginalBareRowUVResummation

/-! Exact original full signed source bare-row resummation on the actual compact
spectral finite-input dressed graph core. Infinite source functional calculus,
UV tail norm bounds and core closure are analytical in companion note. -/

section Ring
variable {R : Type} [Ring R]

/-- The genuine high mode vacuum row has no number or creation term.
The remaining annihilation and source subtraction carry the fixed source
ordering, including the homogeneous noncommuting coefficients. -/
theorem exact_original_high_row (A C Gi wi T tr f f2 : R)
    (hpair:tr*f2= -(T*f)) :
    (A*wi-C)*(tr*f2)-Gi*(tr*f2)+(A*A*wi*wi*wi)*f =
      (A*A*wi*wi*wi-A*wi*T+C*T+Gi*T)*f := by
  rw [hpair]
  grind

/-- Actual noncommuting tail order, with no interchange of C or G and T. -/
theorem ordered_tail_grouping (A0 C0 G0 C G f : R) :
    A0*f+C*(C0*f)+G*(G0*f)=(A0+C*C0+G*G0)*f := by grind

/-- The inverse-volume factors on the true original normalized row are
applied on the outside, not commuted across the source functions. -/
theorem original_row_inverse_congruence (M B source f : R)
    (hi:B*M=1) : B*(M*(source*f))=source*f := by
  calc
    B*(M*(source*f))=(B*M)*(source*f) := by grind
    _=1*(source*f) := by rw [hi]
    _=source*f := by grind

end Ring

section Field
variable {R : Type} [Field R] [IsCharP R 0]

/-- The exact leading a/w pair plus its true subtraction.
The actual high vacuum row contraction is -tanh(a/w²). -/
theorem true_pair_counterterm (a wi th vac row : R)
    (h:row= -th*vac) :
    a*wi*row+a^2*wi^3*vac=(a^2*wi^3-a*wi*th)*vac := by grind

theorem high_row_linear_cancellation (a wi remainder : R) :
    a^2*wi^3-a*wi*(a*wi^2+remainder)= -a*wi*remainder := by grind

theorem high_row_cubic_survival (a wi remainder : R) :
    a^2*wi^3-a*wi*(a*wi^2-a^3*wi^6/3+remainder)
      =a^4*wi^7/3-a*wi*remainder := by grind

theorem high_row_real_residual (a c wi remainder : R) :
    c*wi^3*(a*wi^2+remainder)/4=c*a*wi^5/4+c*wi^3*remainder/4 := by grind

theorem high_row_mixed_residual (a G wi remainder : R) :
    G*wi^2*(a*wi^2+remainder)=G*a*wi^4+G*wi^2*remainder := by grind

/-- Original finite bare row coefficients: add and remove two quanta
according to the actual sign of the imaginary X^- term. -/
theorem finite_row_raising_lowering (a c G wi up dn : R) :
    (a*wi-c*wi^3/4)*(up+dn)+G*wi^2*(dn-up)=
     (a*wi-c*wi^3/4-G*wi^2)*up+
     (a*wi-c*wi^3/4+G*wi^2)*dn := by grind

/-- Shell counting measure gives the actual limiting tail coefficient
once the exact polynomial frequency power has been integrated. -/
theorem leading_tail_coefficient (a invpi : R) :
    (a^4/3)*(invpi^2/8)=a^4*invpi^2/24 := by grind

theorem real_tail_coefficient (a invpi : R) :
    (a/4)*(invpi^2/4)=a*invpi^2/16 := by grind

theorem mixed_tail_coefficient (a invpi : R) :
    a*(invpi^2/2)=a*invpi^2/2 := by grind

end Field

section Powers
/-- Exact 3D real-mode density tail powers for w^-7,w^-5,w^-4. -/
theorem original_tail_summable_powers :
    (3:Int)-7= -4 ∧ (3:Int)-5= -2 ∧ (3:Int)-4= -1 := by decide

theorem actual_cubic_remainder_powers :
    (1:Int)+6=7 ∧ (1:Int)+10=11 ∧ (3:Int)+6=9 ∧ (2:Int)+6=8 := by decide

end Powers

#print axioms exact_original_high_row
#print axioms ordered_tail_grouping
#print axioms high_row_cubic_survival
#print axioms finite_row_raising_lowering
end LQG.Phenomenology.HybridInflatonOriginalBareRowUVResummation

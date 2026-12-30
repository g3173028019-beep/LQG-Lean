import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonFullSignedCutoffVolumeRecurrence
/-! Exact algebra of the genuine normalized full renormalized cutoff
highest shift blocks and the full-band local volume equation. Infinite
source domains and weak/spectral constructions are analytic. -/

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem lambda_two_step (i x y prod : R)
    (h:i*i= -1) (hp:prod=(i*x)*(i*y)) :
    prod= -(x*y) := by grind

theorem squared_auxiliary_highest_step
    (c coeff l1 l2 b1 b2 p : R)
    (hc:c= -(16*coeff*l1*l2*b1*b2*p^2)) :
    -c/4=4*coeff*l1*l2*b1*b2*p^2 := by grind

theorem highest_shift_sum
    (a1 a2 k B p Q C u : R)
    (hC:C= -4*B*p^2) (hu:u=a1*a2*k-C*Q/4) :
    u=a1*a2*k+B*p^2*Q := by grind

theorem neighboring_ratio_factors
    (G pi t n1 n2 l1 l2 A B bL bR bMid : R)
    (ht:t=n1*n2*l1*l2)
    (ha:A=4*pi^4*G^4*t*bL*bMid^2*bR)
    (hb:B=16*pi^3*G^3*l1*l2*bL^2*bR^2) :
    4*bL*bR*A = pi*G*n1*n2*bMid^2*B := by grind

theorem highest_zero_level
    (A B k p Q r : R) (hr:A=B*r)
    (h:B*r*k+B*p^2*Q=0) (hn:B≠0) :
    p^2*Q= -r*k := by grind

theorem forward_full_row
    (T invT x2 x1 x0 xm1 xm2 L O Lm Tm : R)
    (hi:T*invT=1)
    (h:x2= -invT*(L*x1+O*x0+Lm*xm1+Tm*xm2)) :
    T*x2+L*x1+O*x0+Lm*xm1+Tm*xm2=0 := by grind

theorem backward_full_row
    (T invT x2 x1 x0 xm1 xm2 L O Lm Tm : R)
    (hi:Tm*invT=1)
    (h:xm2= -invT*(T*x2+L*x1+O*x0+Lm*xm1)) :
    T*x2+L*x1+O*x0+Lm*xm1+Tm*xm2=0 := by grind

theorem actual_band_row_at_spectral_parameter
    (T x2 x1 x0 xm1 xm2 L O Lm Tm E : R)
    (h:T*x2+L*x1+(O-E)*x0+Lm*xm1+Tm*xm2=0) :
    T*x2+L*x1+O*x0+Lm*xm1+Tm*xm2=E*x0 := by grind

theorem counterterm_dominant_rescaling
    (A B k ki p Q T : R)
    (hi:k*ki=1) (h:T=A*k+B*p^2*Q) :
    T*ki=A+B*p^2*Q*ki := by grind

end Field

#print axioms lambda_two_step
#print axioms highest_shift_sum
#print axioms neighboring_ratio_factors
#print axioms forward_full_row
end LQG.Phenomenology.HybridInflatonFullSignedCutoffVolumeRecurrence

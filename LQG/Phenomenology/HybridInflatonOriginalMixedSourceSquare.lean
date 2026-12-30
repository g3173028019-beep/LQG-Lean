import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonOriginalMixedSourceSquare

/-! Finite order-sensitive source identities. The analytic source graph,
quadratic expectation and unbounded signed numerical range proof is in the note. -/

section Ring
variable {R : Type} [Ring R]

theorem exact_reordered_background_factor
    (b b13 b43 l : R) (hb : b13*b=b43) :
    b13*l*b = l*b43 + (b13*l-l*b13)*b := by
  calc
    _ = l*(b13*b)+(b13*l-l*b13)*b := by grind
    _ = _ := by rw [hb]

theorem mixed_sum_on_original_order
    (b b13 b23 l p : R)
    (hb:b13*b23=b) (hrev:b23*b13=b)
    (hp:b13*p=p*b13) (hp2:b23*p=p*b23) :
    (b*l*b13)*(p*b23)+(b23*p)*(b13*l*b)
      = b*l*p*b+b*p*l*b := by
  have h1:(b*l*b13)*(p*b23)=b*l*p*b := by
    calc
      (b*l*b13)*(p*b23) = (b*l)*((b13*p)*b23) := by grind
      _ = (b*l)*((p*b13)*b23) := by rw [hp]
      _ = (b*l)*(p*(b13*b23)) := by grind
      _ = b*l*p*b := by rw [hb]; grind
  have h2:(b23*p)*(b13*l*b)=b*p*l*b := by
    calc
      (b23*p)*(b13*l*b) = ((b23*p)*b13)*l*b := by grind
      _ = (b23*(p*b13))*l*b := by grind
      _ = (b23*(b13*p))*l*b := by rw [hp]
      _ = ((b23*b13)*p)*l*b := by grind
      _ = b*p*l*b := by rw [hrev]
  rw [h1,h2]

theorem actual_mixed_commutator
    (b l p m : R) (h:l*p-p*l=m) :
    b*l*p*b-b*p*l*b=b*m*b := by
  rw [←h]; grind

theorem square_defect
    (kadj radj k r : R) :
    kadj*k-(kadj+radj)*(k+r)
      = -(kadj*r)-(radj*k)-(radj*r) := by
  grind

end Ring

section Field
variable {R : Type} [Field R]

theorem mixed_factor_symmetrization
    (jp pj qp pq i : R)
    (h:qp-pq=i) :
    2*(jp*qp+pj*pq)=(jp+pj)*(qp+pq)+i*(jp-pj) := by grind

theorem full_residual_coefficients
    (g K2 P2 J2 q2 p2 qp wInv : R) :
    -2*g*(P2*(p2-1/2)*wInv+J2*(q2-1/2)*wInv^3
      +qp*wInv^2 + P2*(q2-1/2)*wInv
      +(K2-J2)*(q2-1/2)*wInv^3)
    = -2*g*(P2*(q2+p2-1)*wInv+K2*(q2-1/2)*wInv^3+qp*wInv^2) := by grind

theorem original_mode_coefficients
    (w wi a d c n x q2 p2 : R)
    (hw:w*wi=1) (hn:2*n=q2+p2-1) (hx:x=q2-p2) [IsCharP R 0] :
    4*(w*n+a*(2*n+x)*wi-d*n*wi-c*(2*n+x)*wi^3/4)
     = (2*w+8*a*wi-2*d*wi-2*c*wi^3)*q2
       +(2*w-2*d*wi)*p2-2*w-4*a*wi+2*d*wi+c*wi^3 := by grind

theorem two_real_balanced_pair_expectation
    (A B D s2 sInv2 q1 q2 p1 p2 x1 x2 : R)
    (hq1:2*q1=s2) (hq2:2*q2=s2)
    (hp1:2*p1=sInv2) (hp2:2*p2=sInv2)
    (hx1:x1=0) (hx2:x2=0) [IsCharP R 0] :
    A*q1+B*p1+D*x1+(A*q2+B*p2+D*x2)
    = A*s2+B*sInv2 := by grind

end Field

#print axioms exact_reordered_background_factor
#print axioms mixed_sum_on_original_order
#print axioms actual_mixed_commutator
#print axioms original_mode_coefficients
end LQG.Phenomenology.HybridInflatonOriginalMixedSourceSquare

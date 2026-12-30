import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeAGowdyPhysicalAsymptoticDecoupling

/-! Exact algebra for the full original scheme-A Gowdy interaction
on a regular physical clock band. Compactness and spectral dynamics
are analytic in the companion note. -/

section Ring
variable {R : Type} [CommRing R]

/-- Local graph row can be solved for the positive shifted exact
onsite fibre without attempting products of H0 and Hint. -/
theorem local_onsite_row (a ap g f fp fm F c b : R)
    (h : g=a*fp+ap*fm+F+c*f) :
    F+b*f=g-a*fp-ap*fm+(b-c)*f := by grind

theorem exact_free_difference (a ap f fp fm A H0 B Hint c : R) :
    (a*fp+ap*fm+A*H0+B*Hint+c*f)-
      (a*fp+ap*fm+A*H0+c*f)=B*Hint := by grind

theorem scale_tail (r ri B W : R)
    (hr:r*ri=1) (hb:B=ri^2) (hw:W=ri) :
    B*r=W := by grind

theorem local_shift_cancellation (F b V X : R) (h:V=F+b*X) :
    V-b*X=F := by grind

end Ring

section Ordered
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

theorem cutoff_tail_difference (p q err : R)
    (h : p+err=q) : q-p=err := by grind

theorem product_tail_control (b w c : R) (h : b≤c*w) (hw : 0≤w) :
    b*w≤c*w^2 := by
  have h1 := OrderedRing.mul_nonneg (show 0≤c*w-b by grind) hw
  grind

end Ordered

#print axioms local_onsite_row
#print axioms exact_free_difference
#print axioms scale_tail
#print axioms product_tail_control
end LQG.Phenomenology.SchemeAGowdyPhysicalAsymptoticDecoupling

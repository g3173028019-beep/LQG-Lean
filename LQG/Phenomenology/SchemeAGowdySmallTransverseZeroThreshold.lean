import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeAGowdySmallTransverseZeroThreshold

/-! Exact transverse quadratic pencil and common-eigenvector
Krein comparison. Infinite-dimensional separability and physical
threshold/cutoff claims are analytical in the note. -/

section Field
variable {R : Type} [Field R]

theorem transverse_pencil_difference
    (s t si ti A D T : R)
    (hs:s*si=1) (ht:t*ti=1) :
    (T+si*A+s*D)-(T+ti*A+t*D)
       = (s-t)*(D-si*ti*A) := by grind

theorem cross_zero_comparison
    (s t si ti A D T : R)
    (hs:s*si=1) (ht:t*ti=1)
    (h1:T+si*A+s*D=0)
    (h2:T+ti*A+t*D=0) :
    (s-t)*(D-si*ti*A)=0 := by grind

theorem krein_cross_metric
    (A Dm Dp D sInv tInv : R)
    (hd:D=Dp-Dm) :
    sInv*tInv*A+Dm-Dp=sInv*tInv*A-D := by grind

theorem signed_orthogonal_separation
    (u v cross delta : R)
    (hu:u=1) (hv:v=1) (hc:cross=0)
    (h:delta=u+v-2*cross) : delta=2 := by grind

theorem negative_orthogonal_separation
    (u v cross delta : R)
    (hu:u= -1) (hv:v= -1) (hc:cross=0)
    (h:delta=u+v-2*cross) : delta= -2 := by grind

/-- Completing the genuine source form lower estimate in √h. -/
theorem threshold_square
    (d di x B z C : R) (hi:d*di=1) :
    d*x^2-2*B*z*x+C =
      d*(x-B*z*di)^2+C-B^2*z^2*di := by grind

theorem source_small_parameter_margin
    (A si B d : R) (h:d=A*si^2-2*B) :
    A*si^2=d+2*B := by grind

end Field

#print axioms transverse_pencil_difference
#print axioms krein_cross_metric
#print axioms threshold_square
end LQG.Phenomenology.SchemeAGowdySmallTransverseZeroThreshold

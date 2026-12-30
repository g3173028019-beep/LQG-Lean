import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.SchemeAGowdyTransverseThresholdCompactness

/-! Scalar coefficient identities for actual transverse pencil
continuity, localization and joint shell/cutoff comparison.
The uniform source graph compactness is analytical in the note. -/

section Field
variable {R : Type} [Field R]

theorem source_fock_coefficient_difference (A B s t : R) :
    (A+s^2*B)-(A+t^2*B)=(s-t)*(s+t)*B := by grind

theorem source_pencil_difference (T A D s t : R) :
    (s*T+A+s^2*D)-(t*T+A+t^2*D) =
      (s-t)*(T+(s+t)*D) := by grind

theorem square_root_graph_form (r a b : R) (h:r^2=a*b) :
    a*b=r^2 := by grind

theorem nonneutral_cross_limit (Q c : R) (h:Q=c) (hc:c=0) :
    Q=0 := by grind

theorem detector_cutoff_decomposition
    (fp f g hp h : R)
    (h1:fp=f+hp) (h2:f=g+h) :
    fp-g=hp+h := by grind

end Field

#print axioms source_fock_coefficient_difference
#print axioms source_pencil_difference
end LQG.Phenomenology.SchemeAGowdyTransverseThresholdCompactness

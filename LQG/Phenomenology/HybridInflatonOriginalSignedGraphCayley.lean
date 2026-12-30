import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonOriginalSignedGraphCayley

/-! Original signed source finite graph Cayley interpolation identities.
Actual Hilbert partial isometries, real phase choices, graph/source
interpolation and strong spectral convergence are analytical. -/

section Ring
variable {R : Type} [Ring R]

/-- Exact original graph interpolation: if the tested input/output pair
is mapped by the signed Cayley map, both source and input are retained. -/
theorem cayley_graph_pair (u s f i : R)
    (h:u*(s-i*f)=s+i*f) :
    (u-1)*(s-i*f)=2*(i*f) := by
  calc
    (u-1)*(s-i*f)=u*(s-i*f)-(s-i*f) := by grind
    _=2*(i*f) := by rw [h]; grind

theorem exact_graph_output_from_cayley (i V C : R)
    (h:(V-1)*C=i*(V+1)) :
    (V-1)*C=(i*V)+i := by rw [h]; grind

/-- Original real ghost-free inverse transform denominator; no master
square is used in the actual signed spectrum. -/
theorem shifted_cayley_denominator (i z V : R) :
    i*(V+1)-z*(V-1)=(i-z)*V+(i+z) := by grind

theorem general_shifted_resolvent_subtraction (U V c d : R) :
    (c*U+d)-(c*V+d)=c*(U-V) := by grind

end Ring

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem signed_graph_imaginary_difference (i s f : R) :
    (s+i*f)-(s-i*f)=2*i*f := by grind

theorem signed_cayley_denominator_at_epsilon (i e U : R) :
    (i-i*e)*U+(i+i*e)=i*((1-e)*U+(1+e)) := by grind

theorem positive_window_denominator_gap (e : R) :
    (1+e)-(1-e)=2*e := by grind

/-- Scalar symbolic form of the Cayley resolvent difference; the actual
noncommuting operator identity is derived by ordered products in the note. -/
theorem cayley_resolvent_cross_difference (U V c d : R) :
    (U-1)*(c*V+d)-(V-1)*(c*U+d)=(c+d)*(U-V) := by grind

theorem exact_constraint_zero_projection_prefactor (e r : R) :
    (e*r)*e=e^2*r := by grind

/-- Symmetric graph norm Gram: the signed imaginary tests give identical
Gram factors once source symmetry cancels both cross terms. -/
theorem original_signed_graph_gram (ss ff sf fs i : R)
    (h:sf=fs) :
    ss+ff+i*sf-i*fs=ss+ff-i*sf+i*fs := by grind

end Field

#print axioms cayley_graph_pair
#print axioms shifted_cayley_denominator
#print axioms cayley_resolvent_cross_difference
#print axioms original_signed_graph_gram
end LQG.Phenomenology.HybridInflatonOriginalSignedGraphCayley

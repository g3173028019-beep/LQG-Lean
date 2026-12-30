import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonFullNormalizedCutoffZeroWeyl

/-! Exact actual spectator-pair spectral and lattice residual arithmetic;
the source-graph numerical range, Hilbert Weyl and UV scope in the note. -/

section Field
variable {R : Type} [Field R] [IsCharP R 0]

theorem actual_spectator_residual_split
    (lambda w E delta x : R)
    (hdelta:delta=x-lambda) :
    x+2*w-E = delta+(lambda+2*w-E) := by grind

theorem normalized_active_mode_coefficient
    (w wi a d c A : R)
    (hw:w*wi=1)
    (h:A=w/2+2*a*wi-d*wi/2-c*wi^3/2) :
    2*w*A=w^2+4*a-d-c*wi^2 := by grind

theorem actual_lattice_two_residuals
    (r n1 n2 n3 s1 s2 : R)
    (h1:s1=r^2-n1^2) (h2:s2=s1-n2^2) :
    n1^2+n2^2+n3^2-r^2=n3^2-s2 := by grind

theorem nearest_integer_squared_error
    (z delta n : R) (h:n=z+delta) :
    n^2-z^2=2*z*delta+delta^2 := by grind

theorem radius_difference_rationalization
    (r norm err inv : R)
    (he:err=norm^2-r^2) (hi:(norm+r)*inv=1) :
    norm-r=err*inv := by grind

theorem exact_pair_energy_residual
    (p x r n : R)
    (h:x=4*p*r) :
    4*p*n-x=4*p*(n-r) := by grind

end Field

theorem balanced_spectator_particle_charge :
    (1:Int)-1=0 := by decide

theorem balanced_spectator_energy (w : Nat) :
    w*1+w*1=2*w := by omega

#print axioms normalized_active_mode_coefficient
#print axioms actual_lattice_two_residuals
#print axioms radius_difference_rationalization
end LQG.Phenomenology.HybridInflatonFullNormalizedCutoffZeroWeyl

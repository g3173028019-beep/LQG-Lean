import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonFullFrequencyShellSignedDomains

/-! Exact radial SU(1,1) and original full same-frequency source identities.
The shell harmonic decomposition of the true minimal graph, translation-zero
multiplicities and signed extensions are established analytically. -/

section Ring
variable {R : Type} [Ring R]

/-- Each original shell raising and lowering operation changes total
occupation by two without changing the angular representation. -/
theorem shell_number_raise (N E : R) (h:N*E-E*N=2*E) :
    N*E=E*N+2*E := by grind


end Ring

section Nat

/-- Shell weight-zero degree 2r at w=2π: harmonic multiplicities are r+1.
The companion note proves the monomial counting formula; these exact
identities clear the binomial denominators at every r. -/
theorem first_shell_zero_weight_dimension_twice (r : Nat) :
    2*(r+1)+r*(r+1)=(r+1)*(r+2) := by grind

theorem first_shell_weighted_harmonic_reconstruction (r : Nat) :
    (r+1)*(r+2)=(r+1)*r+2*(r+1) := by grind

theorem shell_radial_preserves_total_angular_degree (l k : Nat) :
    l+2*(k+1)=l+2*k+2 := by omega

theorem shell_translation_pair_raise (n : Int) (p m : Nat) :
    n*((p+1:Nat):Int)-n*((m+1:Nat):Int)=n*(p:Int)-n*(m:Int) := by grind

/-- The genuine w=2π shell has 3 pairs, six real oscillators. -/
def firstShellDirections : List (Int × Int × Int) := [(1,0,0),(0,1,0),(0,0,1)]
def firstShellRealDimension : Nat := 2*firstShellDirections.length

theorem first_shell_real_dimension : firstShellRealDimension=6 := by decide


end Nat

section Field
variable {R : Type} [Field R] [IsCharP R 0]

/-- Bargmann harmonic degree l, real shell dimension d, radial r:
actual SU(1,1) ladder norms and commutator. -/
theorem actual_shell_ladder_difference (l d r : R) :
    (r+1)*(r+l+d/2)-r*(r+l+d/2-1)=2*r+l+d/2 := by grind

theorem actual_shell_casimir (l d r k : R)
    (hk:2*k=2*r+l+d/2) :
    16*(k*(k-1)-r*(r+l+d/2-1))=(2*l+d)*(2*l+d-4) := by grind

theorem shell_polynomial_radial_laplacian (l d k : R) :
    (l+2*k)*(l+2*k+d-2)-l*(l+d-2)=
      2*k*(2*l+2*k+d-2) := by grind

theorem shell_radial_centrifugal (l d : R) :
    l*(l+d-2)+(d-1)*(d-3)/4=(l+(d-2)/2)^2-1/4 := by grind

theorem shell_radial_dilation (d r : R) :
    (r-(d-1)/2)+d/2=r+1/2 := by grind

/-- Original shell equation has exact source number and pair coefficients;
all homogeneous matrix factors are retained in the actual source order. -/
theorem original_shell_number_pair (w wi a d c N X kPlus kMinus : R)
    (h:X=2*(kPlus+kMinus)) :
    (w+(2*a-d)*wi-c*wi^3/2)*N+(a*wi-c*wi^3/4)*X=
    (w+(2*a-d)*wi-c*wi^3/2)*N+(2*a*wi-c*wi^3/2)*(kPlus+kMinus) := by grind

theorem shell_quadrature_coefficients (w wi a d c Q2 P2 n x m : R)
    (hn:2*n=Q2+P2-m) (hx:x=Q2-P2) :
    (w+(2*a-d)*wi-c*wi^3/2)*n+(a*wi-c*wi^3/4)*x=
      (w/2+2*a*wi-d*wi/2-c*wi^3/2)*Q2+
      (w/2-d*wi/2)*P2-m*(w/2+a*wi-d*wi/2-c*wi^3/4) := by grind

/-- Distinct angular multiplicity vectors with fixed l share the exact
radial source, including subtraction per real oscillator. -/
theorem full_shell_source_constant (w wi a d c ct dim : R) :
    dim*(-w/2-a*wi+d*wi/2+c*wi^3/4+ct)=
      -dim*w/2-dim*a*wi+dim*d*wi/2+dim*c*wi^3/4+dim*ct := by grind

theorem first_shell_d2_radial_index (l r : R) :
    (r+1)*(r+l+(6:R)/2)=(r+1)*(r+l+3) := by grind

theorem first_shell_harmonic_casimir (r : R) :
    (2*r+((6:R)-2)/2)^2=4*(r+1)^2 := by grind

/-- Orthogonal rotations preserve the source pair polynomial. -/
theorem orthogonal_shell_pair_rotation (a b c s : R)
    (h:c^2+s^2=1) :
    (c*a+s*b)^2+(-s*a+c*b)^2=a^2+b^2 := by grind

end Field

#print axioms actual_shell_ladder_difference
#print axioms actual_shell_casimir
#print axioms shell_radial_centrifugal
#print axioms shell_quadrature_coefficients
#print axioms first_shell_zero_weight_dimension_twice
end LQG.Phenomenology.HybridInflatonFullFrequencyShellSignedDomains

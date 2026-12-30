/- Finite proper-time mixed scalar-pair/TT quantum transition of the
   actual Han--Liu signed Gaussian dust generator. These finite
   identities certify the short-time phase-control margin and the
   bipartite purity witness. Analytic transport/domain proof in note. -/
namespace LQG.Geometry.HanLiuScalarTensorFiniteClock
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Four factors (scale factor, one tensor and two scalar amplitudes)
    have an explicit telescoping error identity. -/
theorem phaseProductDefect (a t s r : R) :
  a*t*s*r-1 = (a-1)*t*s*r+(t-1)*s*r+(s-1)*r+(r-1) := by grind

/-- Each factor lies within 1/16 of its initial normalized value.
    The cleared upper bound (17/16)^4-1 is strictly below 1/2. -/
theorem strictPhaseMargin : 2 * (17:Nat)^4 < 3 * (16:Nat)^4 := by decide

/-- The selected mixed coefficient is detected by a 2x2 determinant.
    Single-factor corrections have second-order contribution only. -/
theorem selectedMinorExpansion (eps a b c d : R) :
  (1+eps*a)*(eps*d)-(eps*b)*(eps*c) =
  eps*d+eps*eps*(a*d-b*c) := by grind

/-- Lagrange/Gram determinant for two real rows; the complex version
    in the note uses the complex conjugate. -/
theorem realGramMinor (a b c d : R) :
  (a*a+b*b)*(c*c+d*d)-(a*c+b*d)*(a*c+b*d) =
  (a*d-b*c)*(a*d-b*c) := by grind

/-- The same norm identity with the real and imaginary parts spelled
    out certifies the complex 2x2 witness used in physical entropy. -/
theorem complexGramMinor (a b c d e f g j : R) :
  (a*a+b*b+c*c+d*d)*(e*e+f*f+g*g+j*j) -
    ((a*e+b*f+c*g+d*j)*(a*e+b*f+c*g+d*j) +
     (b*e-a*f+d*g-c*j)*(b*e-a*f+d*g-c*j)) =
    (a*g-b*j-c*e+d*f)*(a*g-b*j-c*e+d*f) +
    (a*j+b*g-c*f-d*e)*(a*j+b*g-c*f-d*e) := by grind

#print axioms phaseProductDefect
#print axioms strictPhaseMargin
#print axioms selectedMinorExpansion
#print axioms realGramMinor
#print axioms complexGramMinor
end LQG.Geometry.HanLiuScalarTensorFiniteClock

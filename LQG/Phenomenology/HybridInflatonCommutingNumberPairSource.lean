import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridInflatonCommutingNumberPairSource

/-! Exact original F^- number/pair reorganization and its oscillator
energy coefficients. Whole spectral/direct-integral proofs analytic. -/

section Field
variable {R : Type} [Field R]

theorem number_coefficient_split
    (Fp Fm a Dpi : R)
    (hp:Fp=4*a)
    (hm:Fm=Fp-2*Dpi) :
    Fm=4*a-2*Dpi := by grind

theorem number_pair_combination
    (q p n X : R)
    (hn:2*n=q^2+p^2-1)
    (hx:X=q^2-p^2) :
    2*n+X=2*q^2-1 := by grind

theorem augmented_frequency
    (w wi xi A B Omega : R)
    (hw:w*wi=1)
    (ha:2*A=w)
    (hb:2*B=w+4*xi*wi)
    (ho:Omega^2=4*A*B) :
    Omega^2=w^2+4*xi := by grind

theorem augmented_vacuum_rationalization
    (w wi xi Omega e : R)
    (hw:w*wi=1)
    (ho:Omega^2=w^2+4*xi)
    (he:2*e=Omega-w-2*xi*wi+2*xi^2*wi^3) :
    e*(Omega+w)^3=4*xi^3*wi^3*(Omega+3*w) := by grind

theorem cubic_scale (C x scale eps z : R)
    (hx:x=scale*z) (he:C*scale^3=eps) :
    C*x^3=eps*z^3 := by grind

theorem scalar_shift_constant (w wi xi e : R)
    (he:e= -w/2-xi*wi+xi^2*wi^3) :
    e= -w/2-xi*wi+xi^2*wi^3 := by grind

end Field

#print axioms number_pair_combination
#print axioms augmented_frequency
#print axioms augmented_vacuum_rationalization
end LQG.Phenomenology.HybridInflatonCommutingNumberPairSource

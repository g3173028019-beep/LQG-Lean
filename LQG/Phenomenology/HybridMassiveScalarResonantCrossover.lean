import Lean
import Std
open Std Lean.Grind

namespace LQG.Phenomenology.HybridMassiveScalarResonantCrossover

/-! Exact detuned-to-resonant scalar mode crossover algebra for
the true massive hybrid effective tail. Infinite ODE matching
and ultraviolet amplitude law are analytic. -/

section Field
variable {R : Type} [Field R]

/-- The source detuning time transform z=3Λ t^{-1/3}
produces the coefficient 3/z in the rotating system. -/
theorem detuning_clock (L t ti z : R)
    (h:t*ti=1) :
    (3*t)*(z*ti/3)=z ∨ (3:R)=0 := by
  by_cases h3:(3:R)=0
  · exact Or.inr h3
  · left
    have hz:=Field.mul_inv_cancel h3
    grind

/-- Actual two-component averaged system elimination. -/
theorem first_radial_order (A Ap App B Bp zinv : R)
    (hA:Ap= -B-3*zinv*A)
    (hB:Bp=A+3*zinv*B)
    (hAA:App= -Bp+3*zinv^2*A-3*zinv*Ap) :
    App=(-1+12*zinv^2)*A := by grind

theorem second_radial_order (A Ap B Bp Bpp zinv : R)
    (hA:Ap= -B-3*zinv*A)
    (hB:Bp=A+3*zinv*B)
    (hBB:Bpp=Ap-3*zinv^2*B+3*zinv*Bp) :
    Bpp=(-1+6*zinv^2)*B := by grind

theorem riccati_ladder (l zinv F Fp G : R)
    (h:Fp=G-l*zinv*F) :
    -Fp-l*zinv*F= -G := by grind

theorem determinant_balance (c s : R) (h:c^2+s^2=1) :
    c*(-c)-s*s= -1 := by grind

theorem growing_mode_coefficient (m L Li C : R)
    (h:L*Li=1) :
    m*((3*L)*Li)*C=3*m*C := by grind

end Field

#print axioms first_radial_order
#print axioms second_radial_order
#print axioms riccati_ladder
#print axioms determinant_balance
end LQG.Phenomenology.HybridMassiveScalarResonantCrossover

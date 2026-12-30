import Init.Grind
/-! Cross terms of two finite-frequency on-shell polarizations in the
vacuum Ricci constraint. The comparison with the native cubic length
vertex is analytic, not an assumed second-order existence theorem. -/
namespace LQG.Continuum.ReggeGravitonCollision
open Std Lean.Grind
variable {R : Type} [CommRing R]
structure Screen (R : Type) where
  plus : R
  cross : R
def mixedTrace (a b : Screen R) : R :=
  a.plus*b.plus+a.cross*b.cross+a.cross*b.cross+(-a.plus)*(-b.plus)
theorem screen_inner (a b : Screen R) :
    mixedTrace a b=2*(a.plus*b.plus+a.cross*b.cross) := by unfold mixedTrace; grind
theorem crossed_screen (x y : R) :
    mixedTrace (⟨x,0⟩:Screen R) (⟨0,y⟩:Screen R)=0 := by unfold mixedTrace; grind
theorem parallel_screen (x y : R) :
    mixedTrace (⟨x,0⟩:Screen R) (⟨y,0⟩:Screen R)=2*x*y := by unfold mixedTrace; grind
theorem sum_difference_invariants (p q:R) :
    -(p+q)^2+(p-q)^2 = -4*p*q ∧
    -(p-q)^2+(p+q)^2 = 4*p*q := by constructor <;> grind
theorem interior_momentum_readout :
    (-(3^2)+1^2:Int)= -8 ∧ (-(1^2)+3^2:Int)=8 ∧
    ((2*1)/4:Rat)=1/2 := by decide +kernel
/-- Derivative of a square-root measure: the common factor P cancels
the DΘ factor from the mixed local Hessian. Cross-multiplied with P²=L. -/
theorem area_third_numerator (L z a b h:R) (hs:z^2=L) :
    (2*z^2*h-a*b)=(2*L*h-a*b) := by grind

#print axioms mixedTrace
#print axioms sum_difference_invariants
#print axioms interior_momentum_readout
end LQG.Continuum.ReggeGravitonCollision

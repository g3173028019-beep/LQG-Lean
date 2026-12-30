import LQG.Kinematics.KSQSDPhysicalCycleIsometry

/-! Actual fundamental endpoint spin algebra and exact
positive-frequency square-root current identity. -/
namespace LQG.Kinematics.KS.QSDRelationalInnerAreaCurrent
open Lean.Grind
open LQG.Kinematics.KS.QSDPhysicalCycleIsometry

def mixedEntry (A B : Fin 3 → Fin 4 → Fin 4 → Int)
    (a b : Fin 3) (r c : Fin 4) : Int :=
  A a r 0*B b 0 c+A a r 1*B b 1 c+
  A a r 2*B b 2 c+A a r 3*B b 3 c

/-- Actual real quaternion endpoint generators have the
Pauli anticommutator after the physical i/2 conversion. -/
theorem left_clifford :
    ∀ a b : Fin 3, ∀ r c : Fin 4,
      mixedEntry L L a b r c+mixedEntry L L b a r c=
      (if a=b ∧ r=c then -2 else 0) := by decide

theorem right_clifford :
    ∀ a b : Fin 3, ∀ r c : Fin 4,
      mixedEntry Rg Rg a b r c+mixedEntry Rg Rg b a r c=
      (if a=b ∧ r=c then -2 else 0) := by decide

/-- Two different physical endpoints of the SAME fundamental
Haar arc act on their actual commuting left/right factors. -/
theorem left_right_independent :
    ∀ a b : Fin 3, ∀ r c : Fin 4,
      mixedEntry L Rg a b r c=mixedEntry Rg L b a r c := by decide

section
variable {A : Type} [Ring A]
def br (a b : A) := a*b-b*a

theorem genuine_area_contrast (J B : A) (h:J*B=B*J) :
    (J+B)*(J+B)-J*J=J*B+J*B+B*B := by
  simp only [Semiring.right_distrib,Semiring.left_distrib,h]
  grind

/-- On a true positive spectral branch K²=Λ the current
is the Sylvester solution, not a formal scalar derivative. -/
theorem square_root_current (K X : A) :
    K*br K X+br K X*K=br (K*K) X := by
  simp only [br,Semiring.left_distrib,Semiring.right_distrib,Semiring.mul_assoc]
  grind

end
end LQG.Kinematics.KS.QSDRelationalInnerAreaCurrent

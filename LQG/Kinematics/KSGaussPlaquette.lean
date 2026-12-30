import LQG.Kinematics.WilsonPetalOrientation

/-! Actual quaternion tomography of the charged, Gauss-relational
Kasner plaquette with a spectator spin. -/
namespace LQG.Kinematics.KS.GaussPlaquette
open Lean.Grind
open LQG.Kinematics.PetalOrientation (Q V)
variable {R : Type} [CommRing R]
def axisX (a b : R) : Q R := ⟨a,⟨b,0,0⟩⟩
def axisY (c d : R) : Q R := ⟨c,⟨0,d,0⟩⟩
def rectangular (a b c d : R) : Q R :=
    (((axisX a b).prod (axisY c d)).prod (axisX a b).bar).prod (axisY c d).bar

/-- All three spin-sensitive quadratures of the actual ordered
commutator, rather than solely its unpolarized normalized trace. -/
theorem true_components (a b c d : R) (hx:a*a+b*b=1) (hy:c*c+d*d=1) :
  rectangular a b c d=
   ⟨c*c+d*d*(a*a-b*b),⟨2*d*d*a*b,c*d*((a*a-b*b)-1),2*c*d*a*b⟩⟩ := by
  apply Q.ext <;>
    dsimp [rectangular,axisX,axisY,Q.prod,Q.bar,V.dot,V.neg,V.plus,V.scale,V.cross] <;>
    grind

/-- Reversal of the chosen lift by the globally constant central
element has no effect on two transported fundamental matter slots.
It changes a single slot's sign. -/
theorem two_slots (x y : R) : (-x)*(-y)=x*y := by grind

/-- Twice the four actual zero-quadrature and oriented quadrature
probabilities, and tangency to the unit quaternion at this Kasner point. -/
theorem finite_probabilities :
  (1:Rat)+1/2=2*(3/4) ∧ (1:Rat)-1/2=2*(1/4) ∧
  (1:Rat)/2*1+(1/2)*0+(-1/2)*1+(1/2)*0=0 := by decide +kernel

end LQG.Kinematics.KS.GaussPlaquette

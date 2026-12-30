import LQG.Kinematics.KSQSDTemporaryZeroEffective
import LQG.Kinematics.KSQSDDirectEuclideanInsertion

/-! Full ordinary nested Lorentzian near-stretched volume bounds.
The analytic spectral estimate is recorded in the companion note.
These are exact rectangular algebra and doubled spin powers. -/
namespace LQG.Kinematics.KS.QSDNearStretchedLorentzianBound
open Lean.Grind
section
variable {R : Type} [Ring R]

/-- Separate actual high spectral volume from the actual
low spectral piece, on both sides of a true insertion. -/
theorem spectral_difference (highOut lowOut highIn lowIn x : R) :
    (highOut+lowOut)*x-x*(highIn+lowIn)=
      (highOut*x-x*highIn)+(lowOut*x-x*lowIn) := by
  simp only [Semiring.left_distrib, Semiring.right_distrib]
  grind

/-- Inner ordinary K has both volume endpoints retained. -/
theorem nested_word_difference (vOut vIn e xOut xIn : R) :
    xOut*(vOut*e-e*vIn)-(vOut*e-e*vIn)*xIn =
      xOut*vOut*e-xOut*e*vIn-vOut*e*xIn+e*vIn*xIn := by
  simp only [Ring.sub_eq_add_neg, Semiring.left_distrib, Semiring.right_distrib,
    Ring.mul_neg, Ring.neg_mul, Semiring.mul_assoc]
  grind

end

/-- Doubled j exponents for v, its insertion difference,
E, inner K and two K factors times an outer volume difference:
dimensionless j sqrt(d), sqrt(j d), sqrt(j d),
j^(3/2)d, j^(7/2)d^(5/2). -/
theorem nested_near_stretched_exponents :
    let v := (2:Nat)
    let dv := (1:Nat)
    let e := dv
    let k := v+e
    let t := 2*k+dv
    k=3 ∧ t=7 := by decide +kernel

end LQG.Kinematics.KS.QSDNearStretchedLorentzianBound


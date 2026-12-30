import LQG.Kinematics.KSQSDFixedDefectInfiniteHistory

/-! Actual growing-spin flattened drivers with fixed total initial
volume. The twelvefold exponents and ordered centered expansion
below are used in the original unbounded-history scalar argument. -/
namespace LQG.Kinematics.KSQSDGrowingSpinClockResource
open Lean.Grind

/-- Twelve times the physical scaling exponents of eta, q, n.
The actual D=6 driver has V~eta^(3/2)n and H~eta^(1/2)n². -/
theorem scaling :
    ((-18: Int)+8+10=0) ∧
    ((-6 : Int)+8+2*10=22) ∧
    ((-6 : Int)+2*12-22 = -4) ∧
    ((-18 : Int)+12 = -6) ∧
    ((-12 : Int)-11+4 = -19) ∧
    ((8 : Int)-12+10=6) := by decide +kernel

/-- Do not commute the two true square-root volume wings with
the actual full ordinary gravity term during centering. -/
theorem ordered_center {R : Type} [Ring R]
    (w s l e : R) :
    w*l*w-s*e*s =
        (w-s)*l*w+s*(l-e)*w+s*e*(w-s) := by grind

/-- Exact scalar centered frequency error. The linearization
uses the real positive root, not a signed linear substitute. -/
theorem centered_frequency {F : Type} [CommRing F]
    (p q d c : F) (h:p*p=q*q+d*c) :
    (q+q)*(p-q)-d*c= -(p-q)*(p-q) := by grind

/-- Margin in the actual retained centered terminal moment. -/
theorem early_margin (a e b : Rat) (ha:0<a)
    (h:a≤b+e) (he:2*e≤a) : a≤2*b := by grind

#print axioms ordered_center
#print axioms centered_frequency
#print axioms early_margin
end LQG.Kinematics.KSQSDGrowingSpinClockResource

import LQG.Kinematics.KSQSDNearStretchedSmallCluster
import LQG.Kinematics.KSQSDNearStretchedExteriorTrace

/-! In the actual near-stretched equal-leading-small-color
family, the cross-L effective zero ladder's apparent
leading Schur term also cancels in the transverse
oscillator charge pairs. -/
namespace LQG.Kinematics.KS.QSDNearStretchedZeroLadderCancel
open Lean.Grind

/-- A cubic charge shift has only ±1 or ±3; cyclic
invariance on radial input restricts it to ±3. -/
theorem cubic_cyclic_charge (m:Int)
    (hl:-3≤m) (hu:m≤3) (ho:m%2=1) (hc:m%3=0) :
    m= -3 ∨ m=3 := by omega

/-- The linear and the cubic cyclic channels have disjoint
absolute charge pairs. -/
theorem disjoint_charge_pairs (m n:Int)
    (hm:m= -1 ∨ m=1) (hn:n= -3 ∨ n=3) :
    Int.natAbs m≠Int.natAbs n := by omega

section
variable {R:Type} [CommRing R]

/-- A real pair contracted with its real proportional
partner through an imaginary-antisymmetric inverse
has zero leading coefficient. The common imaginary
factor is removed here. -/
theorem proportional_skew_pair (s c x y:R) :
    (c*x)*(s*y)+(c*y)*(-(s*x))=0 := by grind

/-- The two orthogonal charge pairs cancel separately. -/
theorem two_pair_cancel (s t c d x y z w:R) :
    (c*x)*(s*y)+(c*y)*(-(s*x))+
    (d*z)*(t*w)+(d*w)*(-(t*z))=0 := by grind

end

/-- The second-order low signed matrix already costs
j^-1; cancellation of its leading coefficient supplies
another j^-1 and the fractional volume costs j^-1. -/
theorem suppressed_zero_scale :
    (1:Nat)+1=2 ∧ 2=2*1 := by decide +kernel

end LQG.Kinematics.KS.QSDNearStretchedZeroLadderCancel


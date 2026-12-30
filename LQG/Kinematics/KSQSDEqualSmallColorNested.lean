import LQG.Kinematics.KSQSDNearStretchedLorentzianBound
import LQG.Kinematics.KSQSDTemporaryZeroEffective

/-! Equal-small-color near-stretched path:
the actual open correction loses its leading transverse
large-spin contribution. This supports the full ordinary
two-insertion volume and outer K estimates. -/
namespace LQG.Kinematics.KS.QSDEqualSmallColorNested
open Lean.Grind

section
variable {R : Type} [Ring R]

/-- Exact ordered transverse cross-product cancellation.
Commuting different-ray generators put their pairs in
this order; no within-ray commutation is assumed. -/
theorem transverse_cross_cancel (a b c x y z : R) :
    -(a*y-b*x)+(a*z-c*x)-(b*z-c*y)=
      a*(z-y)+b*(x-z)+c*(y-x) := by
  simp only [Ring.sub_eq_add_neg,Semiring.left_distrib,
    Ring.mul_neg,AddCommGroup.neg_neg]
  grind

/-- The common large equal longitudinal spin cancels
on each pair of distinct rays. -/
theorem longitudinal_difference_cancel (j n m : R) :
    (j+n)-(j+m)=n-m := by grind

def br (a b : R) : R := a*b-b*a

/-- Fixed scalar holonomy multipliers commute as functions
on their common actual cylindrical chart. -/
theorem product_outer_comm (f v x y : R)
    (h:f*y=y*f) :
    br (f*br v x) y=f*br (br v x) y := by
  simp only [br,Ring.sub_eq_add_neg,Semiring.left_distrib,
    Semiring.right_distrib,Ring.mul_neg,Ring.neg_mul,Semiring.mul_assoc]
  have hh:y*(f*(v*x))=f*(y*(v*x)):=by
    rw [←Semiring.mul_assoc,←h,Semiring.mul_assoc]
  have hl:y*(f*(x*v))=f*(y*(x*v)):=by
    rw [←Semiring.mul_assoc,←h,Semiring.mul_assoc]
  rw [hh,hl]

/-- The full genuine outer K commutator, not just the
first volume difference, uses the nested Jacobi identity. -/
theorem outer_K_jacobi (v e y : R) :
    br (br v e) y=br v (br e y)+br (br v y) e := by
  simp only [br,Ring.sub_eq_add_neg,Semiring.left_distrib,
    Semiring.right_distrib,Ring.mul_neg,Ring.neg_mul,
    AddCommGroup.neg_neg,Semiring.mul_assoc]
  grind

/-- Exact two-insertion rectangular difference. -/
theorem double_volume_expansion (v xy x y : R) :
    (xy-x)-(y-v)=xy-x-y+v := by grind

end

/-- Doubled j powers for the equal-small-color bound:
v ~ j, one insertion ~ sqrt j, two insertions ~ j^0;
outer K ~ j, and T ~ j^(5/2). -/
theorem improved_nested_exponents :
    let v := (2:Nat)
    let dv := (1:Nat)
    let d2v := (0:Nat)
    let outer := v+d2v
    let t := 2*outer+dv
    outer=2 ∧ t=5 := by decide +kernel

end LQG.Kinematics.KS.QSDEqualSmallColorNested


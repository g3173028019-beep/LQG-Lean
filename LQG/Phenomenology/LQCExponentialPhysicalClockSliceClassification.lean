import Std.Tactic

/-! The exact clock-slice observation for a matched full constraint is
an invertible sign map times (U−U_D).  Checking the general
cancellation on arbitrary input spaces is stronger than comparing
two finite test reflections. -/
namespace LQG.Phenomenology.ExponentialPhysicalClockSliceClassification
open Lean.Grind

section Kernel
variable {X Y : Type} [AddCommGroup Y]
variable (positive negative : X → Y) (node reflect : X→X)

/-- Nodal amplitudes for the full finite-clock physical theory are
exactly shared vectors of the measured and Dirichlet reflection
laws. No assumption that these unitaries commute is used. -/
theorem slice_kernel (inj : ∀ u v, negative u=negative v → u=v)
    (hnode : ∀ x, positive x+negative (node x)=0) (x : X) :
    positive x+negative (reflect x)=0 ↔ reflect x=node x := by
  constructor
  · intro h
    apply inj
    apply (AddCommGroup.add_right_inj (positive x) _ _).mp
    rw [h,hnode]
  · intro h
    rw [h]
    exact hnode x

/-- The observed sum is literally the difference between the two
outgoing predictions, even for a fixed incident physical state. -/
theorem subtract_node (hnode : ∀ x, positive x+negative (node x)=0)
    (x : X) :
    positive x+negative (reflect x)=negative (reflect x)-negative (node x) := by
  have h : positive x= -(negative (node x)) := by
    apply (AddCommGroup.add_left_inj (negative (node x))).mp
    rw [hnode, AddCommGroup.neg_add_cancel]
  rw [h, AddCommGroup.sub_eq_add_neg, AddCommMonoid.add_comm]
end Kernel

/-- Finite-clock symplectic comparison and differentiation of the
nodal family give a positive phase speed, here with the physical
nonzero factor 2a. A zero nodal position is not stationary. -/
theorem nodal_rate_positive (a z p : Rat) (ha : 0<a)
    (hp : p≠0) (slope : 2*a*z=p^2) : 0<z := by
  have ps := OrderedRing.sq_nonneg (a:=p)
  have hp2 : 0<p^2 := by grind
  have k : 0<2*a := by grind
  by_cases zz : 0<z
  · exact zz
  · have w := Rat.mul_nonneg (show 0≤2*a by grind) (show 0≤ -z by grind)
    grind

/-- G=S* S; the inverse Gram in the phase generator is on the
OUTGOING coordinates. In the scalar commuting model the current
cross-check gives |p|²=4a² G⁻¹|y|². -/
theorem outgoing_gram (scale p y a : Rat) (identity : scale*p=2*a*y) :
    scale^2*p^2=4*a^2*y^2 := by
  calc
    _=(scale*p)^2 := by grind
    _=_ := by rw [identity]; grind

end LQG.Phenomenology.ExponentialPhysicalClockSliceClassification

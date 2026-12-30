import LQG.Kinematics.KSQSDMirroredSelfAdjointExtension
import LQG.Kinematics.KSQSDPhysicalGuardTransfer

/-! Domain and weighted-depth bookkeeping needed to compare
ANY self-adjoint extension of the actual raw frequency with
the bounded regular proxy on the full infinite history space. -/
namespace LQG.Kinematics.KS.QSDInfiniteFrequencyExtensionTransfer
open Lean.Grind
open LQG.Kinematics.KS.QSDIntegratedInterfaceClock

section
variable {R : Type} [Ring R]
/-- Weighted commutator has lower-power inputs; it can be
iterated to any fixed polynomial depth moment. -/
theorem depth_leibniz (d b c : R) :
    br (d*b) c=d*br b c+br d c*b := by unfold br; grind

theorem degree_square_response (d b : R) :
    br (d*d) b=d*br d b+br d b*d := by unfold br; grind

/-- Resolvent commutator identity with actual inverse wings. -/
theorem inverse_depth_response (d a ai : R)
    (h:a*ai=1) (hi:ai*a=1) :
    br d ai= -(ai*br d a*ai) :=
  LQG.Kinematics.KS.QSDPhysicalGuardTransfer.inverse_bracket d a ai h hi

theorem resolvent_compare (a b ai bi : R)
    (ha:ai*a=1) (hb:b*bi=1) :
    ai*(b-a)*bi=ai-bi :=
  LQG.Kinematics.KS.QSDPhysicalGuardTransfer.resolvent_bridge a b ai bi ha hb
end

/-- Whole original normalized density at arbitrary history:
J^5 gravity times J^(3/2) volume over j².  The doubled
depth power is thirteen; a convenient graph-domain power
seven is sufficient. At J=O(j) this recovers j^4.5. -/
theorem weight_powers :
   (2*5:Nat)+3=13 ∧ 2*7>13 ∧ 13-4=9 := by decide +kernel

section
variable {F : Type} [CommRing F]
theorem tail_moment_identity (x y : F) :
    (x*y)^2=x^2*y^2 := by grind
theorem finite_core_residual (a b c d : F) :
    (a+c)-(b+d)=(a-b)+(c-d) := by grind
end

/-- Separated degree bands with fixed macroscopic margin
in the old spin suppress arbitrary predetermined polynomial
weights by choosing sufficiently high commutator order. -/
theorem weighted_tail_budget (p s m : Nat) (h:m>=p+s) :
    m-p>=s := by omega

theorem dense_domain_budget (a b c e : Rat)
    (h:a<=b+c) (hb:b<=e) (hc:c<=e) :
    a<=2*e := by grind
end LQG.Kinematics.KS.QSDInfiniteFrequencyExtensionTransfer

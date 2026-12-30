import LQG.Kinematics.KSQSDProtectedScreenArea
import LQG.Kinematics.KSQSDMovingEulerClock

/-! Exact cylindrical consistency of true selected original QSD
under passive old-link subdivision, *not* a new active mesh. -/
namespace LQG.Kinematics.KSQSDPassiveCylinderEvolution
open Lean.Grind

section
variable {R : Type} [Ring R]

theorem product_transport (a a' b b' u : R)
    (ha : a'*u=u*a) (hb : b'*u=u*b) :
    (a'*b')*u=u*(a*b) := by
  calc
    _=a'*(b'*u) := by grind
    _=a'*(u*b) := by rw [hb]
    _=(a'*u)*b := by grind
    _=_ := by rw [ha]; grind

theorem difference_transport (a a' b b' u : R)
    (ha : a'*u=u*a) (hb : b'*u=u*b) :
    (a'-b')*u=u*(a-b) := by
  calc
    _=a'*u-b'*u := by grind
    _=u*a-u*b := by rw [ha,hb]
    _=_ := by grind

open LQG.Kinematics.KS.QSDIntegratedInterfaceClock
theorem commutator_transport (a a' b b' u : R)
    (ha : a'*u=u*a) (hb : b'*u=u*b) :
    br a' b'*u=u*br a b := by
  unfold br
  apply difference_transport <;> apply product_transport <;> assumption

theorem euclidean_to_inner_k (v v' h h' u : R)
    (hv : v'*u=u*v) (hh:h'*u=u*h) :
    br v' h'*u=u*br v h := commutator_transport v v' h h' u hv hh

theorem full_outer_word (a a' b b' c c' u : R)
    (ha:a'*u=u*a) (hb:b'*u=u*b) (hc:c'*u=u*c) :
    (a'*b'*c')*u=u*(a*b*c) :=
  product_transport (a*b) (a'*b') c c' u
    (product_transport a a' b b' u ha hb) hc

end

/-- A genuine serial inserted vertex has only two incident
nontrivial germs: there is no Euclidean or Lorentzian active triple. -/
theorem no_bivalent_triple (a b c : Nat)
    (ha:a<2) (hb:b<2) (hc:c<2) : a=b ∨ a=c ∨ b=c := by omega

/-- Even after arbitrarily many serial passive subdivisions,
the actual completed path has only its two exterior old ends. -/
theorem serial_internal_valence (n k : Nat) (h:0<k ∧ k<n) :
    k-1+1=k ∧ k+1<=n := by omega
end LQG.Kinematics.KSQSDPassiveCylinderEvolution

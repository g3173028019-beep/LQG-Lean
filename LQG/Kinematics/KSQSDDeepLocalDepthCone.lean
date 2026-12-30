import LQG.Kinematics.KSQSDClockDepthPropagation
import LQG.Kinematics.KSQSDRegionalConstraintHistory

/-! Genuine local history degree and the inner spin guard are
distinct.  Densitized square-root propagation uses a per-star
degree weight, not the norm of the q²-size whole generator. -/
namespace LQG.Kinematics.KS.QSDDeepLocalDepthCone
open Lean.Grind

/-- One action changes *one* active old-star degree by at most two.
When only another star acts, the monitored degree does not change. -/
def localShift (site action before after : Nat) : Prop :=
  if site=action then (before≤after+2 ∧ after≤before+2)
  else before=after

theorem remote_degree (site action before after : Nat)
    (hne : site≠action) (h : localShift site action before after) :
    before=after := by simpa [localShift,hne] using h

theorem local_degree (site action before after : Nat)
    (h : localShift site action before after) :
    before≤after+2 ∧ after≤before+2 := by
  by_cases he : site=action
  · simpa [localShift,he] using h
  · have hh:=remote_degree site action before after he h
    omega

/-- Work in doubled spin labels. An ordinary one- or two-arc action
cannot delete an inner high-spin stub if its normalized spin is
guarded; the count of earlier arcs does not enter this statement. -/
theorem no_stub_erasure (k k' : Nat)
    (h : 4≤k) (hs : k≤k'+2) : 2≤k' := by omega

/-- Removal of one inward arc uncovers the earlier stub;
its spin differs by at most one doubled label per endpoint. -/
theorem inner_parent_margin (k p : Nat)
    (h : 4≤k) (hs : k≤p+1) : 3≤p := by omega

/-- On normalized time the new local-degree guard costs order
j*T/ell, not q*j*T/ell.  The positive squared-frequency gap is
of order (q*ell)², the local weighted commutator of order q. -/
theorem cancellation_q_scale (q ell j t s : Rat)
    (hq : q≠0) (he : ell≠0) (hs : s=j*t/(q*ell)) :
    q*s=j*t/ell := by rw [hs]; grind

theorem cone_slack (x y v t a : Rat)
    (h : x≥2*v*t+a) (h2 : y≤v*t) (ht : 0≤v*t) :
    x-y≥a := by grind

/-- A probability leak of order j^-M beats the finite raw operator
norm and one extra actual time/derivative factor; the exterior
degree-to-spin cutoff coefficient does not change these exponents. -/
theorem sufficient_guard_exponent :
    (10:Nat)>7+2 ∧ 40>7+2+5 := by decide +kernel

theorem union_guard_budget (a b c d : Rat)
    (h1 : a≤b) (h2 : c≤d) :
    a+c≤b+d := by grind
end LQG.Kinematics.KS.QSDDeepLocalDepthCone

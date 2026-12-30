import LQG.Kinematics.KSQSDOneRecipeClock

/-! An intrinsic equal-volume dark register and a final elapsed-duration
filter. The filter order is important when the terminal geometry and
elapsed proper duration do not commute. -/
namespace LQG.Kinematics.KSQSDPureFlaggedClock
open Lean.Grind

def orderedChildren : List (Nat×Nat) :=
  [(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)]

theorem actual_history_count :
    orderedChildren.Nodup ∧ orderedChildren.length=6 ∧
      ∀ p∈orderedChildren, p.1<3 ∧ p.2<3 ∧ p.1≠p.2 := by decide +kernel

/-- Two equal-volume states on each of the six radial histories, three
distinct two-dimensional backward parents, one common backward bare T. -/
theorem joint_dark_capacity (angular parent root rank : Nat)
    (ha : 12≤angular) (hp : parent≤6) (hr : root≤1)
    (h : rank≤parent+root) : 5≤angular-rank := by omega

/-- A Heisenberg effect preserving the reducing flag blocks has exactly
zero off-diagonal entry between distinct actual flag projectors. -/
theorem no_flag_cross {R : Type} [Ring R] (pi pj X : R)
    (ho : pi*pj=0) (hc : X*pj=pj*X) : pi*X*pj=0 := by
  rw [Semiring.mul_assoc, hc, ←Semiring.mul_assoc, ho, Semiring.zero_mul]

/-- At one terminal event: duration-selected geometry yes; duration-
selected geometry no; duration out of window. No commuting of m and X. -/
theorem terminal_complete {R : Type} [Ring R] (l m X r : R) :
    l*(m*X*m)*r + l*(m*(1-X)*m)*r + l*(1-m*m)*r=l*r := by
  have h1 : l*(m*X*m)*r + l*(m*(1-X)*m)*r = l*(m*m)*r := by
    rw [←Semiring.right_distrib, ←Semiring.left_distrib, ←Semiring.right_distrib,
      ←Semiring.left_distrib]
    have hx : X+(1-X)=1 := by grind
    rw [hx,Semiring.mul_one]
  rw [h1, ←Semiring.right_distrib, ←Semiring.left_distrib]
  have hm : m*m+(1-m*m)=1 := by grind
  rw [hm,Semiring.mul_one]

/-- A selected branch's joint probability lower bound is independent
of destructive phase in all other flag branches. -/
theorem protected_weight (w p tail lo : Rat)
    (hw : 0<w) (hp : 0<lo) (hlo : lo≤p) (ht : 0≤tail) :
    0<w*lo ∧ w*lo≤w*p+tail := by
  have hn := OrderedRing.mul_nonneg (show 0≤w by grind) (show 0≤p-lo by grind)
  exact ⟨OrderedRing.mul_pos hw hp, by grind⟩

#print axioms joint_dark_capacity
#print axioms no_flag_cross
#print axioms terminal_complete
end LQG.Kinematics.KSQSDPureFlaggedClock

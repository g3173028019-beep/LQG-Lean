import Std.Tactic

/-! Integer charge networks and the SU(2) fusion-dimension index in
the distorted charged-isolated-horizon state count, arXiv:1801.00747v1. -/
namespace LQG.Kinematics.KS.ChargedIHCount
open Lean.Grind

/-- First charge k=1,...,r; for each k there are 2m+1-k
remaining ordered in-range (a,b) of sum -k. -/
def side (m : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => side m r + (2*m+1-(r+1))

theorem twice_side (m r : Nat) (hr : r ≤ m) :
    2*side m r + r*(r+1) = 2*r*(2*m+1) := by
  induction r with
  | zero => simp [side]
  | succ r ih =>
    have hp := ih (by omega)
    have hs : 2*m+1-(r+1)+(r+1)=2*m+1 := by omega
    have hz : (r+1)*(r+1+1)=r*(r+1)+2*(r+1) := by grind
    have hw : 2*(r+1)*(2*m+1)=2*r*(2*m+1)+2*(2*m+1) := by grind
    change 2*(side m r+(2*m+1-(r+1)))+(r+1)*(r+1+1)=2*(r+1)*(2*m+1)
    rw [hz,hw]
    omega

/-- Both signs of the first charge plus the k=0 sector, total charge zero. -/
def triple (m : Nat) := 2*m+1+2*side m m

theorem three_charge_count (m : Nat) : triple m = 3*m^2+3*m+1 := by
  have h := twice_side m m (Nat.le_refl m)
  have hp : 2*m*(2*m+1)=4*m^2+2*m := by grind
  have hq : m*(m+1)=m^2+m := by grind
  rw [hp,hq] at h
  unfold triple
  omega

/-- n,m are twice the two CS spins; 4j(j+1)=t(t+2), t=n+m. -/
theorem dimension_index (n m : Nat) :
    ((n+1)+(m+1))^2 = (n+m)*(n+m+2) + 2*(n+m)+4 := by grind

theorem corrected_area (n m : Nat) :
    (n+m+1)^2=(n+m)*(n+m+2)+1 := by grind

theorem nontrivial_two_half_witness :
    (2+2:Nat)^2-1=15 ∧ (1+1:Nat)*(1+1+2)=8 := by decide

end LQG.Kinematics.KS.ChargedIHCount

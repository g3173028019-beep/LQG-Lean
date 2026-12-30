import LQG.Kinematics.MatterTrivalentSpatialVolume
/-! Nonzero one-channel boundary state: three actual spatial edges
(1/2,1/2,3/2), a singly occupied fermion spin 1/2. The polynomial
[13][23][43] is expanded on every magnetic coefficient, not assumed
to be a singlet. This is an exceptional *zero*-volume gauge-invariant
state despite a possible noncoplanar embedding of the three edges. -/
namespace LQG.Kinematics.Matter.Trivalent
open Lean.Grind
variable {K:Type} [CommRing K] [DecidableEq K]
def δ (l:K):K:=if l=0 then 1 else 0
def weight (x:K):K:=if x=0 then 1 else if x=1 then -1 else 0
def sat (x y z:K) (b:Bool):K:=
 weight x*weight y*(if b then -1 else 1)*δ (x+y+z+(if b then 1 else 0)-3)
theorem δ_mul (x:K):x*δ x=0:=by unfold δ;split <;> grind
theorem shift_up (one:(1:K)≠0) (x:K):(x+1)*weight (x+1)= -(1-x)*weight x:=by
 unfold weight;grind
theorem shift_down (one:(1:K)≠0) (x:K):(2-x)*weight (x-1)= -x*weight x:=by
 unfold weight;grind

theorem sat_gauss (one:(1:K)≠0):Gauss 1 1 3 (sat:V K):=by
 constructor
 · funext x y z b
   have t0:=δ_mul (x+y+z-3);have t1:=δ_mul (x+y+z-2)
   cases b <;> dsimp [H,H3,sm,sat] <;> grind
 · funext x y z b
   have hx:=shift_up one x;have hy:=shift_up one y
   have t0:=δ_mul (x+y+z-2);have t1:=δ_mul (x+y+z-1)
   cases b <;> dsimp [E,E3,sm,sat] <;> grind
 · funext x y z b
   have hx:=shift_down one x;have hy:=shift_down one y
   have t0:=δ_mul (x+y+z-4);have t1:=δ_mul (x+y+z-3)
   cases b <;> dsimp [F,F3,sm,sat] <;> grind
theorem sat_nonzero : sat (0:K) 0 3 false=1:=by
 dsimp [sat,weight,δ];grind

/-- Fully symmetric first spin, second spin and matter spin: the only
antisymmetry is in their respective bonds with the spin-3/2 edge. -/
theorem sat_pair (one:(1:K)≠0):
 P 1 (sat:V K)=sm 2 sat ∧ R 1 (sat:V K)=sm 2 sat:=by
 constructor <;> funext x y z b
 all_goals have hx:=shift_up one x;have hy:=shift_up one y
 all_goals have dx:=shift_down one x;have dy:=shift_down one y
 all_goals cases b <;> dsimp [P,R,sat,sm] <;> grind

theorem sat_spatial_zero (one:(1:K)≠0) (cancel:∀k:K,4*k=0→k=0):
 q4i 1 1 3 (sat:V K)=sm 0 sat:=by
 have e:=weak_grasp 1 1 3 (sat:V K) (sat_gauss one)
 unfold comm at e;rw [(sat_pair one).1,(sat_pair one).2,p_sm,r_sm,(sat_pair one).1,(sat_pair one).2] at e
 funext x y z b
 have w:=congrFun (congrFun (congrFun (congrFun e x) y) z) b
 dsimp only [minus,sm] at w ⊢
 have u:=cancel (q4i 1 1 3 sat x y z b) (by grind)
 grind
#print axioms sat_gauss
#print axioms sat_spatial_zero
end LQG.Kinematics.Matter.Trivalent

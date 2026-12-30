import Std.Tactic

/-! Signed Lorentz boost from propagation of an actual scalar on the
compact rank-one flat Kasner family. No singular ideal detector at
coincident time is used: only the first separated returning fronts. -/
namespace LQG.Kinematics.KS.KasnerCausalEcho
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The image null polynomial splits into the two Milne null returns.
The reciprocal factor u is already cleared. -/
theorem null_image (rho source u : R) :
    (rho-source*u)*(u*rho-source)
       =u*(rho^2+source^2)-rho*source*(u^2+1) := by grind only

/-- Geodesic source x=0, receiver x=L/4. Put r=exp(vL/4), b=a₀/v.
Three successive *distinct* return times recover exp(vL/2) with no
boost logarithm chosen from the compact Barbero holonomy. -/
def first (b r : R) := b*(r-1)
def second (b r : R) := b*(r^3-1)
def third (b r : R) := b*(r^5-1)

theorem proper_time_ratio (b r : R) :
    third b r-second b r=r^2*(second b r-first b r) := by
  unfold third second first; grind only

theorem emitter_scale (b r : R) :
    second b r-first b r=first b r*r*(r+1) := by
  unfold second first; grind only

/-- Cos(n theta) at theta=pi/2 has no odd Fourier characters in the
coincident-port real/charged propagator; even ones are antiperiodic
on the doubled cover. Normalization is the two oriented windings. -/
def quarter : Nat → Int
  | 0 => 2
  | 1 => 0
  | k+2 => -quarter k

def anti : Nat → Int
  | 0 => 2
  | k+1 => -anti k

theorem exact_single_port_alias (m : Nat) :
    quarter (2*m)=anti m ∧ quarter (2*m+1)=0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    have h₁ : 2*m.succ=2*m+2 := by omega
    have h₂ : 2*m.succ+1=(2*m+1)+2 := by omega
    constructor
    · rw [h₁,quarter,anti,ih.1]
    · rw [h₂,quarter,ih.2]; decide

/-- On the quarter-offset port no two image distances coincide. With
a common orientation this is |4m+1|=|4n+1|: the equality or the
opposite-sign alternative of absolute values. -/
theorem no_merged_images (m n : Int)
    (h:4*m+1=4*n+1 ∨ 4*m+1=-(4*n+1)) : m=n := by omega

end LQG.Kinematics.KS.KasnerCausalEcho

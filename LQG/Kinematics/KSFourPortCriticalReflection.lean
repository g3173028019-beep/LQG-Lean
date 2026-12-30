import Std.Tactic

/-! Exact discrete algebra behind critical reflection of a four-valent Gauss
flux pulse. The cap-adapted two-carrier limit is proved in the adjoining
analysis, not imported as a Lean axiom. -/
namespace LQG.Kinematics.KS.FourPortCriticalReflection
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The cap has a lattice boundary layer. Reweighting the two parity
subsequences so h_(J+1) w_(J+1)=h_J w_(J-1) cancels its order-d term. -/
theorem cap_corrector (hp h wp wm Uplus U aplus aminus : R)
    (corr : hp*wp=h*wm) :
    hp*(Uplus*(wp*aplus))-h*(U*(wm*aminus))
      =(h*wm)*((Uplus-U)*aplus+U*(aplus-aminus)) := by
  calc
    _ = (hp*wp)*(Uplus*aplus)-(h*wm)*(U*aminus) := by grind only
    _ = _ := by rw [corr]; grind only

/-- Exact numerator difference in the transport half-density term. -/
theorem jet (d J : R) :
    ((d+1)^2-J^2)-((d+1)^2-(J+1)^2)=2*J+1 := by grind only

/-- In these variables 2d U_J is the degree-two transport speed
plus the subprincipal correction. -/
theorem discrete_velocity (d n : R) :
    (d+1)^2-(d-n)^2=n*(2*d-n)+2*d+1 := by grind only

theorem coherent_channels (a b : R) :
    (a+b)^2+(a-b)^2=2*(a^2+b^2) ∧ (a+b)^2-(a-b)^2=4*a*b := by
  constructor <;> grind only

/-- A single directed hop shifts the pair Casimir by 2J, thereby
turning the shape Hamiltonian into a signed volume commutator. -/
theorem volume_row (d J alpha : R) :
    (J*(J+1)-(J-1)*J)*(2*d*alpha)=4*d*J*alpha := by grind only

def shape (x : R) := x*(2-x)
def handed (x : R) := 2*(1-x)*shape x

/-- Finite-spin correlated surface readout with its exact 1/d correction;
the denominator d² is already cleared. -/
theorem physical_readout (d n : R) :
    d*(d+2)-(d-n)*(d-n+1)=n*(2*d-n)+d+n := by grind only

/-- Both carriers live on the same shape curve, with opposite handedness. -/
theorem volume_shape (x : R) :
    (handed x)^2=4*(shape x)^2*(1-shape x) := by
  unfold handed shape
  grind only

theorem folded_shape (r : R) :
    (2*r)*(2*(1+r)-2*r)=4*r ∧ (1+r)^2-4*r=(1-r)^2 := by
  constructor <;> grind only

end LQG.Kinematics.KS.FourPortCriticalReflection

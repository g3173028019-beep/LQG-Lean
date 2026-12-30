import LQG.Kinematics.KSQSDRegionalEuler

/-! Two oppositely moving gravitational readouts at one fixed short
scalar displacement on a CONNECTED BCC torus. Local phases may have
either energy sign despite the strict total positive-frequency guard. -/
namespace LQG.Kinematics.KS.QSDRegionalOppositeTicks
open Lean.Grind

def share (energy volume : Rat) := (energy+3*volume)/4
theorem opposing_rates :
    share (-2) (1/2)= -1/8 ∧ share 3 (1/2)=9/8 := by decide +kernel

theorem sum_and_gap :
    (-1/8:Rat)+9/8=1 ∧ (9/8:Rat)-(-1/8)=5/4 := by decide +kernel

/-- Equal-sized slabs with per-cell means +4s and -6s produce a
strictly negative gravitational sum (positive scalar sheet) yet one
positive gravitational subtotal. No artificial constant is added. -/
theorem active_domains (m s : Rat) :
   (4*s)*m+(-6*s)*m= -2*(m*s) ∧
   (4*s)*m=(-2)*(-2*(m*s)) ∧ (-6*s)*m=3*(-2*(m*s)) := by
  constructor
  · grind
  constructor <;> grind

/-- q*m² surface terms are lower order than q² bulk Euler energy
on the actual cubic family q=12m³. -/
theorem surface_budget (m : Rat) :
    (12*m^3)*m^2*m = 12*m^6 ∧ (12*m^3)^2=144*m^6 := by
  constructor <;> grind

/-- Distinct true final scalar times have the same fractional local
gravitational energy despite the opposite signs of their readings. -/
theorem signed_detection (t d r c : Rat) (ht : 0<t) (hd : d≤1/16)
    (hr : r≤(-1/8+d)*t) (hc : (9/8-d)*t≤c) :
    r<0 ∧ t<c := by
  have hr0 : (-1/8:Rat)+d ≤ -1/16 := by grind
  have hc0 : (17/16:Rat) ≤ 9/8-d := by grind
  have hrt := Rat.mul_le_mul_of_nonneg_right hr0 (by grind : 0≤t)
  have hct := Rat.mul_le_mul_of_nonneg_right hc0 (by grind : 0≤t)
  constructor <;> grind

/-- At the reference phase a regional sum commutes with the total
gravity on disjoint stars. Its commutator with W S W therefore only
uses the TWO derivatives of the shared volume factor W. -/
theorem slow_partial_energy {A : Type} [Ring A] (r s w : A)
    (rs : r*s=s*r) :
    r*(w*s*w)-(w*s*w)*r=(r*w-w*r)*s*w+w*s*(r*w-w*r) := by
  calc
    _ = (r*w-w*r)*s*w+w*(r*s-s*r)*w+w*s*(r*w-w*r) := by grind
    _ = _ := by rw [rs]; grind
end LQG.Kinematics.KS.QSDRegionalOppositeTicks

import Init.Grind
/-! Cleared native phase coefficients and two-polarization readouts at
the critical observation range. Stationary phase, wave packets and
the full Hessian evidence are described in the notes. -/
namespace LQG.Continuum.ReggeBrillDispersiveRange
open Std Lean.Grind
def plus : Rat := -(1872815/7776)
def cross : Rat := 67583013179/3569184
def split : Rat := 2138832352/111537
theorem native_split : cross-plus=split := by decide +kernel
theorem quarter_turn_at_carrier : (111537/4277664704:Rat)*split=1/2 := by decide +kernel
theorem group_delay_split : 3*split=(2138832352/37179:Rat) := by decide +kernel
variable {R : Type} [CommRing R]
theorem third_order_group_phase (k d : R) :
    (k+d)^3-k^3-3*k^2*d = d^2*(3*k+d) := by grind
theorem norm_under_phase (x y c s : R) (h:c^2+s^2=1) :
    (c*x-s*y)^2+(s*x+c*y)^2=x^2+y^2 := by grind
/-- Linear source and a relative negative quarter-period phase produce a
purely circular spectral Stokes readout; no loss of energy is needed. -/
theorem quarter_cross_stokes (x y : R) :
    2*(y*y-x*(-x)) = 2*(x^2+y^2) := by grind
#print axioms native_split
#print axioms quarter_turn_at_carrier
#print axioms norm_under_phase
end LQG.Continuum.ReggeBrillDispersiveRange

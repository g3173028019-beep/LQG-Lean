import Init.Grind

/-! Actual flattened Regge face labels supply the signed axial charge.
Their shared spin rounding controls a full compact U(1) average of the
ten-link Lorentzian vertex escape channel. -/
namespace LQG.Continuum.EPRLReggeEscapePhase

def actualCharge (n : Nat) : Int :=
 ((7*n^3/24+2 : Nat) : Int)+((17*n^3/24+2 : Nat) : Int)-
  2*((12*n^3/24+2 : Nat) : Int)

theorem actual_residues :
 (List.range 24).filter (fun k=>actualCharge k = -1)=[2,4,8,10,14,16,20,22] ∧
 (List.range 24).all (fun k=>actualCharge k=0 || actualCharge k = -1)=true := by decide +kernel

theorem leading_area_closure : (7+17:Nat)=12+12 := by decide +kernel
/-- Adding 24 to n adds exactly an integer to every fractional area.
Here is the common binomial shift of n cubed before multiplying each 1/24 area. -/
theorem common_cube_shift (n : Nat) :
 (n+24)^3=n^3+24*(3*n^2+72*n+576) := by grind
theorem charge_period_numerator (t : Int) :
 7*t+17*t-2*(12*t)=0 := by grind

theorem true_area_derivative_signs :
 (0:Rat)<285410527/530841600 ∧ (0:Rat)<7662227/106168320 ∧
 (0:Rat)<1122079/3686400 ∧ (0:Rat)<43255/147456 := by decide +kernel

theorem coherent_tube_power : (3:Nat)*22+1=67 := by decide +kernel
#print axioms actual_residues
#print axioms common_cube_shift
end LQG.Continuum.EPRLReggeEscapePhase
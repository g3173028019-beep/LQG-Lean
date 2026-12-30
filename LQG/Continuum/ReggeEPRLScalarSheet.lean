import LQG.Continuum.ReggeTwoStarWeylCalibration
/-! Restrict the existing actual 24-simplex on-shell Weyl unfolding table
to the two true Brinkmann transverse curvature tensors. -/
namespace LQG.Continuum.ReggeEPRLScalarSheet
open LQG.Continuum.ReggeTwoStarWeylCalibration
def plus : Array Int := #[-1,1,0,0,0,0,0,1,0,0]
def cross : Array Int := #[0,0,-1,0,0,-1,1,0,0,0]
def restrict (i : Nat) (v : Array Int) : Int :=
  (List.range 10).foldl (fun t j => t+element P i j*v[j]!) 0
theorem measured_two_rows :
    restrict 3 plus = -475*384 ∧ restrict 3 cross = 338*384 ∧
    restrict 5 plus = 137*384 ∧ restrict 5 cross = 676*384 := by decide +kernel
theorem denominator : (10368:Int)=27*384 := by decide +kernel
theorem det : (-475:Int)*676-338*137 = -367406 := by decide +kernel
theorem extract_plus (a b : Rat) :
    338*(137*a+676*b)-676*(-475*a+338*b)=367406*a := by grind
theorem extract_cross (a b : Rat) :
    137*(-475*a+338*b)+475*(137*a+676*b)=367406*b := by grind
theorem sensitivity : (27:Rat)*(676+338)/367406 < 3/40 := by decide +kernel
theorem intensity_settings : (1+2)*2=6 := by decide +kernel
#print axioms measured_two_rows
#print axioms extract_plus
#print axioms extract_cross
end LQG.Continuum.ReggeEPRLScalarSheet

import Init.Grind
/-! Exact four-slice winding coefficient from the measured antisymmetric
Lorentz-star covariance. Signed Laurent coefficients are deterministically
packed, with the alias and carry bounds in the companion note. -/
namespace LQG.Continuum.HanInducedToronPotential
def h (a b : Nat) : Int :=
  if a==6 || b==6 then 0 else if a==b then (if a==7 then 16 else 14)
  else if a==7 || b==7 then 8 else if a/2==b/2 then 6 else 7
def c (a b : Nat) : Int := 2*(h 1 0*h a b-h 1 b*h a 0)
def x : Int := 2^64
def δ (j : Nat) : Nat := if j==1 then 1 else if j==2 then 5 else 25
/-- Slopes by one transverse bond; 25 is a common harmless offset. -/
def poly (j k : Nat) : Int :=
  c (2*j) (2*k)*x^25-c (2*j) (2*k+1)*x^(25-δ k)
  -c (2*j+1) (2*k)*x^(25+δ j)+c (2*j+1) (2*k+1)*x^(25+δ j-δ k)
def cube (j k : Nat) : Int :=
  poly j 1*poly 1 k+poly j 2*poly 2 k+poly j 3*poly 3 k
def packed : Int :=
  (([1,2,3] : List Nat).map fun j =>
    (([1,2,3] : List Nat).map fun k => cube j k*cube k j).sum).sum
def centerDigit : Int := ((packed+x^100/2)/x^100)%x
theorem actual_four_cycle : centerDigit = 1314455104 := by decide +kernel
theorem positive_mode : c 2 2+c 3 3=140 := by decide +kernel
theorem coefficient :
    (1314455104:Rat)/(48^8*4^4)=20538361/112717121716224 := by decide +kernel
theorem digit_room : 81*(4096:Nat)^4 < 2^63-1 := by decide +kernel
#print axioms actual_four_cycle
#print axioms coefficient
end LQG.Continuum.HanInducedToronPotential

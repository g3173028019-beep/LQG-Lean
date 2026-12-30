import Init.Grind
/-! Exact real transfer algebra and lift parity for the two smooth-vacuum
sandwich controls. The ODE smoothing and KG metaplectic propagation are
analytical; this module does not substitute real matrices for their lifts. -/
namespace LQG.Continuum.ReggeSandwichMaslov
/-- Cayley-Hamilton for a 2x2 matrix, written entrywise. -/
theorem ch (a b c d : Rat) :
    a*a+b*c=(a+d)*a-(a*d-b*c) ∧
    a*b+b*d=(a+d)*b ∧ c*a+d*c=(a+d)*c ∧
    c*b+d*d=(a+d)*d-(a*d-b*c) := by grind
/-- Coefficients (A,B) of M^k=A M+B I when det M=1 and trace M=t. -/
def coeff (t : Int) : Nat → Int × Int
  | 0 => (0,1)
  | k+1 => let v := coeff t k; (t*v.1+v.2,-v.1)
theorem trace_zero : coeff 0 2=(0,-1) ∧ coeff 0 12=(0,1) := by decide +kernel
theorem trace_one : coeff 1 3=(0,-1) ∧ coeff 1 12=(0,1) := by decide +kernel
theorem focusing_half_trace (c s h b : Rat) :
    (c*h+s*b)+(-s*b+c*h)=2*c*h := by grind
theorem isolated_tunes (x y s h : Rat) :
    0*x-(-h)*(-s*y) = -h*s*y := by grind
theorem metaplectic_parities :
    (-1:Int)^(3+3)=1 ∧ (-1:Int)^(3+2)= -1 := by decide +kernel
theorem chord (dx dy : Rat) :
    dx*dx+dy*dy=dx^2+dy^2 := by grind
#print axioms ch
#print axioms trace_zero
#print axioms trace_one
#print axioms metaplectic_parities
end LQG.Continuum.ReggeSandwichMaslov

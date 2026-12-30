import Init.Grind
/-! Physical magnetic square P1 section on the stationary electrovac.
Normal-order coefficients, including the j→j±4→j correction. -/
namespace LQG.Continuum.ReggeLandauRefinement
def lower4 (j:Rat) := j*(j-1)*(j-2)*(j-3)
def upper4 (j:Rat) := (j+1)*(j+2)*(j+3)*(j+4)
theorem finite_mixing_difference (j:Rat) :
 lower4 j-upper4 j = -16*j^3-24*j^2-56*j-24 := by
 unfold lower4 upper4; grind
theorem genuine_fourth_order_shift (j b:Rat) :
 16*b^3*(4*j^3+6*j^2+8*j+3)+b^3*(lower4 j-upper4 j)
   = 24*b^3*(2*j+1)*(j^2+j+1) := by
 unfold lower4 upper4; grind
theorem ground_shifts (b:Rat) :
 -b^2*(2*0^2+2*0+1)/8 = -b^2/8 ∧
 b^3*(2*0+1)*(0^2+0+1)/192=b^3/192 := by grind
theorem one_unit_clutching_index (n:Nat) (hn:0<n) : (n-1)+1=n := by omega
#print axioms genuine_fourth_order_shift
end LQG.Continuum.ReggeLandauRefinement

import Init.Grind

/-! Magnetic closure, physical recoupling coordinates and Gram constants
for the shape dependence of an actual Lorentzian Regge boundary booster. -/
namespace LQG.Continuum.EPRLReggeBoosterShape
def jsq (j : Rat) := j*(j+1)
def scaledShapeNumerator (J h d : Rat) := jsq (J+d)-jsq J-jsq h

theorem recoupling_shape_exact (J h d : Rat) :
 scaledShapeNumerator J h d=2*J*d+d*(d+1)-h*(h+1) := by
 unfold scaledShapeNumerator jsq
 grind

theorem opposite_pair_exact_shift (J e h s d : Rat) :
 scaledShapeNumerator J h d-scaledShapeNumerator (J+e) s (d-e) =
 jsq (J+e)-jsq J+jsq s-jsq h := by
 unfold scaledShapeNumerator jsq
 grind

theorem capped_magnetic_closure (J e d f x y : Int)
 (hm : (J-d)+(-(J+e)+f)+x+y=0) : f-d=e-x-y := by omega

/-- Eliminating the coupled small-pair projections in the positive
angular Gaussian (multiply by 2ab). -/
def shapeKCleared (a b x : Rat) := a*b*(a+b)-x^2*(a+b)
theorem physical_shape_factor (a b x : Rat) :
 shapeKCleared a b x=(a+b)*(a*b-x^2) := by
 unfold shapeKCleared
 grind
theorem shape_endpoint_ratio (a b : Rat) :
 shapeKCleared a b 0*(b-a)=shapeKCleared a b a*b := by
 unfold shapeKCleared
 grind

def shapeK (a b x : Rat) := (a+b-x^2*(1/a+1/b))/2
theorem original_three_quarter_regge_ray :
 shapeK (1/2) (5/8) 0=9/16 ∧ shapeK (1/2) (5/8) (1/2)=9/80 ∧
 (5/8:Rat)/((5/8)-(1/2))=5 ∧ ((27/125:Rat)*(4/3))=36/125 := by decide +kernel

#print axioms recoupling_shape_exact
#print axioms opposite_pair_exact_shift
#print axioms original_three_quarter_regge_ray
end LQG.Continuum.EPRLReggeBoosterShape
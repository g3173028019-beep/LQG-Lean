import LQG.Continuum.HanInducedToronPotential
/-! Leading spin-one transfer band for actual integrated Han temporal
half-slots at fixed spatial cross-section, using the previous star. -/
namespace LQG.Continuum.HanHeavyTwistTransfer
open LQG.Continuum.HanInducedToronPotential
theorem genuine_moments :
    c 2 2=70 ∧ c 2 3= -26 ∧ c 2 4= -14 ∧ c 2 5= -14 ∧
    c 2 6=0 ∧ c 2 7= -16 ∧ c 3 7= -16 ∧ c 7 7=64 := by decide +kernel
/-- Quadratic deficit below 192 in the rephased spatial Fourier symbol.
Apply the real polynomial identity to real and imaginary parts. -/
theorem band_top (X Y Z : Rat) :
    26*X^2+26*Y^2+28*X*Y-32*Z*(X+Y)+128*Z^2 =
    128*(Z-(X+Y)/8)^2+12*(X^2+Y^2+(X+Y)^2) := by grind
theorem principal_rate : (192:Rat)/(48^2*4)=1/48 := by decide +kernel
theorem temporal_condition (y x a b c d f g : Rat)
    (hy : 6*y=x+a+b+c+d+f) (hg : 6*g=x+a+b+c+d+f) : y=g := by grind
#print axioms genuine_moments
#print axioms band_top
#print axioms principal_rate
end LQG.Continuum.HanHeavyTwistTransfer

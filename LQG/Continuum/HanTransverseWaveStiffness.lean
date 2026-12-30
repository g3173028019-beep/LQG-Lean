import Init.Grind
/-! Coefficients of the Fourier response of the symmetry-restored marginal
of the original Han compact edges after genuine hyperbolic integration. -/
namespace LQG.Continuum.HanTransverseWaveStiffness
def trLapInv : Rat := 4/6+3/8
theorem star_spectrum : trLapInv = 25/24 := by decide +kernel
theorem pin_odd : 2*(trLapInv/6-1/36)/8 = 7/192 := by decide +kernel
theorem pin_even : 2*(trLapInv/8-1/64)/8 = 11/384 := by decide +kernel
theorem transverse_gram (x : Rat) :
    (1-x/4)/3 + (x/4)/4=1/3-x/48 := by grind
theorem transverse_pin (x : Rat) :
    (1-x/4)*(7/192) + (x/4)*(11/384)=7/192-x/512 := by grind
/-- x equals the square of each of the two equal nonzero centered momenta. -/
def common (x : Rat) := 2*x/3-5*x^2/48
def inPlane (x : Rat) := common x*(1/3-x/48)+4*x^2*(7/192-x/512)
def outside (x : Rat) := common x/3+4*x^2*(7/192)
theorem split (x : Rat) :
    -(inPlane x-outside x)/8=x^2/576+13*x^3/18432 := by
  unfold inPlane outside common
  grind
theorem true_waves : 2*((2:Rat)^2/576+13*2^3/18432)=29/1152 := by decide +kernel
theorem infrared : (4:Rat)*(-1/8)*(1/3)^2 = -1/18 := by decide +kernel
theorem null_test (x : Rat) :
    -(1/8)*((-2*x^2/48)*(1/3))=x^2/576 := by grind
#print axioms split
#print axioms true_waves
#print axioms null_test
end LQG.Continuum.HanTransverseWaveStiffness

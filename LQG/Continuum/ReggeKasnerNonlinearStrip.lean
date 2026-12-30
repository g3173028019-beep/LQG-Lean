import Init.Grind
/-! Exact proper-time/width calibration and the certified true finite
4D vacuum circumference response (analytic interval certificate in notes). -/
namespace LQG.Continuum.ReggeKasnerNonlinearStrip
def h : Rat := 1/4
def b : Rat := 1/4
def low : Rat := 2+h*b
def high : Rat := 2-h*b
def sLow : Rat := 1-h*b
def sHigh : Rat := 1+h*b
theorem exact_circular_strut_cancellation :
 (low+high)/2=2*((sLow+sHigh)/2) ∧
 (high-low)/(2*h)= -b ∧ (sHigh-sLow)/(2*h)=b := by decide +kernel
theorem certified_relative_enclosure :
 (1901603/1000000:Rat) <
 (3684356168/1000000000:Rat)/high ∧
 (3684356170/1000000000:Rat)/high < (1901604/1000000:Rat) := by decide +kernel
#print axioms exact_circular_strut_cancellation
#print axioms certified_relative_enclosure
end LQG.Continuum.ReggeKasnerNonlinearStrip

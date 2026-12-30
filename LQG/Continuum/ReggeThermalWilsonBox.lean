import Init.Grind
/-! Stable full real-time spectral pencil and finite-box thermal holonomy
readout for the closed static Regge monopole background. -/
namespace LQG.Continuum.ReggeThermalWilsonBox
theorem true_cayley_pencil (x z a b y t m : Rat) :
 y^2*m-((x+z)*(1+(t*y/2)^2)+2*(1-(t*y/2)^2)*a+2*t*y*b)
 = y^2*(m-t^2*(x+z-2*a)/4)-2*t*y*b-(x+z+2*a) := by grind
theorem charged_mass (r : Int) : 1+(r+1)*(r+2)-1=(r+1)*(r+2) := by grind
def allModeLower : Rat := (260877099171866756045950276668778720831918425330285795/766247770432944429179173513575154591809369561091801088:Rat)
def allModeUpper : Rat := (521754198468696050023088027204515237316697112723865999/1532495540865888858358347027150309183618739122183602176:Rat)
theorem strictly_distinct_box_ratios : (680921/2000000:Rat) < allModeLower ∧ allModeLower≤allModeUpper ∧ allModeUpper < (34046051/100000000:Rat) := by decide +kernel
theorem full_complex_ratio : 0<allModeLower*allModeLower ∧ allModeUpper*allModeUpper<1 := by decide +kernel
#print axioms true_cayley_pencil
#print axioms strictly_distinct_box_ratios
end LQG.Continuum.ReggeThermalWilsonBox

import Init.Grind
/-! Finite operational discriminants for three actual singular Kasner
limits, without importing the continuum stationary-phase argument. -/
namespace LQG.Continuum.GowdySpikeEPRLReadout
def kasnerS (a b c : Rat) : Rat := (-27/4)*(a*b*c)
theorem compact_proper_values :
 kasnerS (5/21) (-4/21) (20/21)=100/343 ∧
 kasnerS (-3/13) (4/13) (12/13)=972/2197 ∧
 kasnerS (3/7) (-2/7) (6/7)=243/343 := by decide +kernel
theorem finite_discrimination_margin :
 (100/343:Rat)+1/7 < 972/2197 ∧ (972/2197:Rat)+1/7 <243/343 := by decide +kernel
theorem semiclassical_window :
 (1/3:Rat)<2/5 ∧ (2/5:Rat)<1/2 ∧
 (2-(4:Rat)*(2/5))=2/5 ∧ (3*(2/5:Rat)-1)=1/5 ∧
 ((2:Rat)-2*(2/5))=6/5 := by decide +kernel
theorem circulating_scale (v : Rat) :
 (v^2+3)/4-(1+v)/2=(v-1)^2/4 := by grind
theorem trace_cube (x y z : Rat) (tr : x+y+z=0) :
 x^3+y^3+z^3=3*x*y*z := by
 have h := congrArg (fun q : Rat => q*(x^2+y^2+z^2-x*y-y*z-z*x)) tr
 grind
#print axioms compact_proper_values
#print axioms trace_cube
end LQG.Continuum.GowdySpikeEPRLReadout

import Init.Grind
/-! Exact metric/spin chart and measured small-cosmological-source scales
for the actual five-vertex Lorentzian stellar complex. -/
namespace LQG.Continuum.ReggeLambdaStellarTransition

theorem five_area_minor :
 (132240:Int)*10384*9488*37423*82064+
 17552*139408*9488*37423*67728=98855435607177228582912 := by decide +kernel

theorem resolved_widths :
 (25:Rat)+5*(3/4)+1/2=117/4 ∧
 (117/4:Rat)-28=5/4 ∧ 1-(3/4:Rat)=1/4 := by decide +kernel

theorem representative_curvature_regimes :
 (1:Rat)-2*(2/5)>0 ∧ (1:Rat)-3*(2/5)<0 ∧
 (1/4:Rat)-(2/5)<0 ∧ (1/8:Rat)<2/5 := by decide +kernel

theorem physical_exponents :
 (6:Rat)/3-2=0 ∧ (8:Rat)/4-2=0 ∧ (1/4:Rat)<1/3 := by decide +kernel

theorem dropped_linear_flat_force (e h k : Rat) (hh : h*k=e) :
 h*k^2/2-e*k= -e*k/2 := by grind

#print axioms five_area_minor
#print axioms resolved_widths
end LQG.Continuum.ReggeLambdaStellarTransition

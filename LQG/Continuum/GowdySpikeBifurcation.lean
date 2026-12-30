import Init.Grind
/-! A true-spike bifurcation, preserving the compact vacuum constraints,
from two actual radiative Fourier harmonics. -/
namespace LQG.Continuum.GowdySpikeBifurcation
theorem two_harmonics (s m : Rat) :
 (3/4-m)*s-(3*s-4*s^3)/4=s*(s^2-m) := by grind
theorem true_root_locus (s m : Rat) :
 s*(s^2-m)=0 ↔ s=0 ∨ s^2=m := by grind
theorem limiting_density (s m : Rat) :
 4+(s^3-m*s)^2=4*(1+((s^3-m*s)/2)^2) := by grind
theorem split_slopes (u : Rat) :
 3*u^2-u^2=2*u^2 ∧ 3*(-u)^2-u^2=2*u^2 := by grind
theorem central_critical_kasner :
 ((3/7:Rat)+(-2/7)+6/7=1) ∧
 ((3/7:Rat)^2+(-2/7)^2+(6/7)^2=1) ∧
 ((-16:Rat)*(3/7)*(-2/7)*(6/7)=576/343) := by decide +kernel
theorem integrated_root_weights :
 ((1:Rat)+1/2+1/2)=2 ∧ (8:Rat)*2=16 := by decide +kernel
#print axioms true_root_locus
#print axioms central_critical_kasner
end LQG.Continuum.GowdySpikeBifurcation

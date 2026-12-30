import Std
namespace LQG.Phenomenology.ThiemannClockPhaseReadout
open Std Lean.Grind
theorem right_flux (ar ai br bi : Rat) :
 (ar+bi)^2+(ai-br)^2-((ar-bi)^2+(ai+br)^2)=4*(ar*bi-ai*br) := by grind
theorem boundary_turn (ar ai br bi c s : Rat) :
 (br*c-ar*s)*(-bi*s-ai*c)-(bi*c-ai*s)*(-br*s-ar*c)=
 (ar*bi-ai*br)*(s^2+c^2) := by grind
theorem disk_flux (q t x y : Rat) :
 (q-x)^2+(t-y)^2-((1-x*q-y*t)^2+(x*t-y*q)^2)=
 (q^2+t^2-1)*(1-x^2-y^2) := by grind
theorem physically_distinguished_angles :
 (3/16 : Rat)/2-1/4= -5/32 ∧ (13/16 : Rat)/2-1/4=5/32 ∧
 (361/6400 : Rat)/(4-2*(361/6400)) < 15/1000 ∧
 (1-(59/1000 : Rat))/(1+59/1000)>888/1000 ∧
 (1+(59/1000 : Rat))/(1-59/1000)<1126/1000 := by decide +kernel
end LQG.Phenomenology.ThiemannClockPhaseReadout
#print axioms LQG.Phenomenology.ThiemannClockPhaseReadout.disk_flux

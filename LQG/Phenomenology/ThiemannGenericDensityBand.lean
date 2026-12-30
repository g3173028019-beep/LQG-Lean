import Std
/-! Bulk five-link density symbol, its two oriented edges and rational
pass/readout margins for the explicit finite odd-offset original tape.
The compact-compression theorem is proved analytically in the note. -/
namespace LQG.Phenomenology.ThiemannGenericDensityBand
open Std Lean.Grind

def p (g x : Rat) : Rat := (1-3*g)/2+2*g*x-(1+g)*(2*x^2-1)/2
theorem complete_square (g x : Rat) :
    (1+g)*p g x=1-((1+g)*x-g)^2 := by dsimp [p];grind
theorem lower_edge (g : Rat) : p g (-1) = -4*g := by dsimp [p];grind
theorem lower_square_witness (g x : Rat) :
    p g x+4*g=(1+x)*(1+3*g-(1+g)*x) := by dsimp [p];grind
theorem mirror_cap_at_one : -(p 1 (-1))/4=1 ∧ (1:Rat)/(4*(1+1))=1/8 := by
  decide +kernel
theorem experiment_margins :
    let a : Rat := 14/10000
    let b : Rat := 5/1000
    (999/1000 : Rat)^2 < 1-a^2 ∧ 999998/1000000 < 1-a^2 ∧
    b+10*a < 4*(1-9952/10000)*(999/1000) := by decide +kernel
theorem selected_standard_gamma :
    let g : Rat := (19/80)^2
    4*g*(1+g)<1 := by decide +kernel
end LQG.Phenomenology.ThiemannGenericDensityBand
#print axioms LQG.Phenomenology.ThiemannGenericDensityBand.complete_square

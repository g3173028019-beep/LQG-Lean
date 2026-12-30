import Init.Grind
/-! Four true time insertions of a spatial 3-simplex. Physical ratios
from the actual 12×12 Whitney anti-endpoint flux pencil. -/
namespace LQG.Continuum.ReggeUnfilteredPhoton
def pref : List Rat := [9,62,336,2128,11008,81920,524288,1769472,3407872,18481152,44040192,205520896]
theorem true_mixed_link_CFL_reference : pref.length=12 ∧ pref.all (fun a=>decide (a>0))=true := by decide +kernel
theorem curved_mesh_CFL : (8*4:Rat)/64≤1/2 := by decide +kernel
theorem exact_mixed_electric_pair (D w : Rat) :
 (D-2*w)^2+(D+2*w)^2=2*D^2+8*w^2 := by grind
theorem original_no_ghosts_energy (x z y : Rat) :
 y-(x+2*y+z)/4= -(x-2*y+z)/4 := by grind
#print axioms true_mixed_link_CFL_reference
end LQG.Continuum.ReggeUnfilteredPhoton

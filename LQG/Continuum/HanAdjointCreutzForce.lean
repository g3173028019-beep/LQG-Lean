import Init.Grind
/-! True Han magnetic representative: compressed spin-j integer loops.
The original eight-slot boost Kirchhoff certificate distinguishes an
opposite-axis passage from a 90-degree turn. Full signed local limit,
Green propagator and Creutz asymptotics are derived in the note. -/
namespace LQG.Continuum.HanAdjointCreutzForce
def L (f : Array Int) (i : Nat) : Int :=
 6*f[i]! - ((List.range 8).filter (fun k => i/2 != k/2)).foldl (fun s k => s + f[k]!) 0
def axisPhi : Array Int := #[8,-8,0,0,0,0,0,0]
def bendPhi : Array Int := #[7,-1,-7,1,0,0,0,0]
def dipole (n i : Nat) : Int := if i=0 then 48 else if i=n then -48 else 0
theorem both_original_star_laplacians :
 (List.range 8).all (fun i => L axisPhi i == dipole 1 i) = true ∧
 (List.range 8).all (fun i => L bendPhi i == dipole 2 i) = true := by decide +kernel
theorem line_and_turn_resistances :
 (16/48:Rat)=1/3 ∧ (14/48:Rat)=7/24 := by decide +kernel
theorem original_boost_perimeter (p j : Rat) :
 (j+1)*((p-4)/3+4*(7/24))=(j+1)*(p/3-1/6) := by grind
theorem one_link_static (j : Rat) :
 2*(j+1)/3+4*j*(j+1)*(1/6)=2*(j+1)^2/3 := by grind
theorem four_contour_weight (a b c d : Rat) :
 (a+b+c+d) + (a+b) - (a+b+c) - (a+b+d) = 0 := by grind
#print axioms both_original_star_laplacians
#print axioms one_link_static
end LQG.Continuum.HanAdjointCreutzForce

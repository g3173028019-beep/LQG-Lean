import Std.Tactic

/-! Exact massive Dirac sea principal angles and the eight-node
counterterm tradeoff of a centered cubic covariant hop. -/
namespace LQG.Kinematics.DiracBarberoSea
open Lean.Grind
variable {R : Type} [CommRing R]

/-- The two helicity 2×2 Hamiltonian vectors form the actual
Bogoliubov angle between the physical and bare-A negative projectors. -/
theorem helicity_gram (m p d : R) :
    (m^2+p^2)*(m^2+(p-d)^2)-(m^2+p*(p-d))^2=m^2*d^2 := by grind
theorem rationalized_defect (m p d E F : R)
    (he:E^2=m^2+p^2) (hf:F^2=m^2+(p-d)^2) :
    (E*F-(m^2+p*(p-d)))*(E*F+(m^2+p*(p-d)))=m^2*d^2 := by grind

/-- Four Brillouin nodes have cos z_1=+1 and four have −1. A
constant on-site correction cannot make both tilt offsets vanish. -/
theorem eight_nodes (x : R) :
    4*(1-x)^2+4*(-1-x)^2=8*(1+x^2) := by grind
theorem physical_repair_tradeoff :
    4*(1-(1:Int))^2+4*(-1-(1:Int))^2=16 ∧
    4*(1-(0:Int))^2+4*(-1-(0:Int))^2=8 := by decide
/-- The covariant symmetric nearest-neighbor average transported by
the intrinsic spin connection supplies cos(z_1), not a constant. -/
theorem intrinsic_mean (i c s : R) : (c+i*s)+(c-i*s)=2*c := by grind
theorem all_node_subtraction (b c lam : R) :
    -b*(c-lam)+b*c=b*lam := by grind

#print axioms helicity_gram
#print axioms rationalized_defect
#print axioms eight_nodes
end LQG.Kinematics.DiracBarberoSea

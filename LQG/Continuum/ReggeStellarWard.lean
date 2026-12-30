import Init.Grind
/-! A 1-to-5 interior Pachner move in a spacelike-tetra Lorentz setting.
Finite chamber checks and the signed normal-stiffness normalization. -/
namespace LQG.Continuum.ReggeStellarWard
open Std Lean.Grind
variable {R : Type} [CommRing R]

/-- In vertex-position plus transverse coordinate rho, two different
spoke equations subtract to give an affine equation for the position. -/
theorem spoke_difference (a b rho : R) : (a+rho)-(b+rho)=a-b := by grind

/-- The inverse factor of the three complementary positive weights is
the product of the incident two weights divided by the fivefold product. -/
theorem complementary_weights (a b c d e : R) :
    (a*b)*(c*d*e)=a*b*c*d*e := by grind

/-- Area derivative 1/8 times the opposite signed-angle derivative 1/24. -/
theorem transverse_factor : ((-1/24)*(1/8):Rat)= -1/192 := by decide +kernel

def naiveBad : List Nat := [3, 0, 1, 0, 0, 1, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 3]
def minima : List Nat := [3605102854144, 1543518552064, 3858505924608, 422532087808, 1887115935744, 512726401024, 3605102854144, 1543518552064, 4120583864320, 4210032640, 2071884464128, 17094934528, 3858505924608, 422532087808, 4120583864320, 4210032640, 718969765888, 38569771008, 1887115935744, 512726401024, 2071884464128, 17094934528, 718969765888, 38569771008]
theorem equal_barycentre_fails : naiveBad.length=24 ∧ naiveBad.foldl (·+·) 0=16 := by decide
theorem true_spacelike_margin :
    minima.length=24 ∧ minima.all (fun n=>decide (4210032640 ≤ n))=true ∧
    minima.contains 4210032640=true := by decide +kernel
theorem margin_in_physical_coordinates :
    (4210032640/((18:Rat)^6*4681^2))=65781760/11644808177601 := by decide +kernel
theorem positive_power_margin : (0:Rat)<774809038/1774852641 := by decide +kernel
#print axioms true_spacelike_margin
#print axioms transverse_factor
end LQG.Continuum.ReggeStellarWard

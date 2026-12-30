import Lean
namespace LQG.SpinFoam.PhysicalNormalCable
open Lean.Grind
variable {K : Type} [CommRing K]
theorem isotropicLeak (j : K) : 3*(j+1)^2-j*(j+1)=(j+1)*(2*j+3) := by grind only
theorem spectralEnergy (rho beta k j : K) : (rho-beta*k)^2+1+(1+beta^2)*((j+1)^2-k^2)=rho^2-k^2+1+(1+beta^2)*j*(j+1)-2*beta*k*rho+(1+beta^2)*(j+1) := by grind only
theorem polarGap (j l : K) : (j+1)^2-(j-l)^2=(l+1)*(2*j+1-l) := by grind only
theorem physicalRatioMargin (u : K) : 140*u-672-7*u^2=28-7*(u-10)^2 := by grind only
def opposite (a b : Fin 4) : Bool := (decide (a.val<2)) != (decide (b.val<2))
def branchNeighbors (a : Fin 4) := ([0,1,2,3] : List (Fin 4)).filter (opposite a)
theorem linkTwoPoints : ∀ a : Fin 4, (branchNeighbors a).length=2 := by decide
#print axioms spectralEnergy
#print axioms linkTwoPoints
end LQG.SpinFoam.PhysicalNormalCable

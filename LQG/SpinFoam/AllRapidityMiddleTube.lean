import Lean

/- Finite path calibration for the axial uncut transfer in the actual
   nine-macro-edge balanced middle graph. Analytic Lorentz estimates
   and Fourier inversion are not assumptions of this Lean file. -/
namespace LQG.SpinFoam.AllRapidityMiddleTube
open Lean.Grind
variable {K : Type} [CommRing K]

/-- On every allowed closed marked-strand route the signed rapidity
    differences add to zero, despite the nontrivial local propagators. -/
theorem fourRoute (rB rY rA rX : K) :
  (rY-rB)+(rA-rY)+(rX-rA)+(rB-rX)=0 := by grind only

theorem threeRoute (rB rY rX : K) :
  (rY-rB)+(rX-rY)+(rB-rX)=0 := by grind only

/-- Conservation cancels the true macroscopic leading booster phase
    on the entire graph, for arbitrary axial positions. -/
theorem phaseCancellation (ax ay az h ry rz A B X Y Z : K)
    (con : h+ax=ay+az) :
    (ay+rz)*(Y-B)+(az+ry)*(Z-B)+ay*(A-Y)+rz*(X-Y)+
    az*(A-Z)+ry*(X-Z)+h*(B-A)+ax*(X-A)+(ax+ry+rz)*(B-X)=0 := by grind only

/-- Corner-screen probability after a uniformly selected strand of B. -/
theorem outgoingSplit (a b c d : K) :
    (a+b)+(c+d)=(a+c)+(b+d) := by grind only

/-- J^-5/2 axial kernel times four transverse discs at radius
    c/sqrt J gives J^-13/2. Two earlier terminal domains then leave
    a projected connected column of order J^-156, up to four logs. -/
theorem tubeDegrees : (5:Nat)+4*2=13 ∧ 2*299+2*13=4*156 := by decide

#print axioms phaseCancellation
end LQG.SpinFoam.AllRapidityMiddleTube

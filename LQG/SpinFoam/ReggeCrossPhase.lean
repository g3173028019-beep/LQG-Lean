import Lean

/- Exact cleared Regge cross-Hessian coefficients and scalar Schur
   elimination algebra. The actual geometric derivative replay and
   full complex Gram phase inequality are supplied analytically. -/
namespace LQG.SpinFoam.ReggeCrossPhase
open Lean.Grind

theorem lengthMixedCleared :
    (101 : Int)*101*840*2464=1515*112*112*1111 := by decide

theorem areaMixedCleared :
    (104494813 : Int)*1463257*840*226597766801560 =
      152902766585941*99969800*1713768*1111 := by decide

theorem schurMixedCleared {R : Type} [CommRing R] (h a b q : R)
    (hq : h*q+b=0) :
    h*(a*q) = -(a*b) := by grind only

theorem phaseRectangleSquare {R : Type} [CommRing R] (r s c : R) :
    r^2+s^2-2*r*s*c=(r-s)^2+2*r*s*(1-c) := by grind only

#print axioms areaMixedCleared
#print axioms schurMixedCleared
end LQG.SpinFoam.ReggeCrossPhase

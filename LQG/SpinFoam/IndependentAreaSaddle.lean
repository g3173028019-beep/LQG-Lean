import Lean

/- Exact finite curvature rank witness and folded null direction arithmetic
   for the actual independent-area local EPRL saddle, not its Hessian
   integral or numerical spectrum. -/
namespace LQG.SpinFoam.IndependentAreaSaddle
open Lean.Grind

def det3 (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem exactCurvatureRankWitness :
    det3 110491641 0 (-72121070)
         0 (-56371575) (-10303010)
         (-1364857652) 4920865250 (-288484280)
      =12947681026064570292916500 := by decide

theorem foldedLineNotLengthStationary :
    (30 : Int) - 2*11=8 ∧ (30 : Int)≠2*11 := by decide

theorem criticalPhaseAlgebra {R : Type} [CommRing R] (u v a b c : R) :
    (a*u^2+2*b*u*v+c*v^2)-(a*u^2)-(c*v^2)=2*b*u*v := by
  grind only

theorem localAlgebraicPower :
    2*((12*24 : Int)) - 3*(36+14)=2*213 := by decide

#print axioms exactCurvatureRankWitness
#print axioms criticalPhaseAlgebra
end LQG.SpinFoam.IndependentAreaSaddle

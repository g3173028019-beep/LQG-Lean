import Lean

/- Exact identities for the rooted triangle sweep, four-volume and
   cancellation of arbitrary intermediate path areas. -/
namespace LQG.SpinFoam.MetricCostRapidity
open Lean.Grind

variable {K V : Type} [CommRing K]
def terminal (u : V) : List V → V
  | [] => u
  | v::vs => terminal v vs

def lineSum (f : V → V → K) (u : V) : List V → K
  | [] => 0
  | v::vs => f u v+lineSum f v vs

theorem exactOriginShift (f : V → V → K) (h : V → K) (u : V) (vs : List V) :
    lineSum (fun x y => f x y+h y-h x) u vs =
    lineSum f u vs+h (terminal u vs)-h u := by
  induction vs generalizing u with
  | nil => simp [lineSum,terminal] <;> grind
  | cons v vs ih =>
    simp only [lineSum,terminal]
    rw [ih v]
    grind only

theorem reversalWeightedCancellation (w x : K) : w*x+w*(-x)=0 := by grind only

theorem boostVariance (l r t : K) :
    2*((1+t)*l^2+(1-t)*r^2)-((1+t)*l+(1-t)*r)^2=(1-t^2)*(l-r)^2 := by
  grind only

theorem faceRadiusHarmonicMean (x y : K) :
    (x+y)^2-4*x*y=(x-y)^2 := by grind only

theorem hingeVolumeCleared (A h g s V3 W3 V4 : K)
    (hV : 3*V3=A*h) (hW : 3*W3=A*g) (hx : 12*V4=A*h*g*s) :
    12*A*V4=9*V3*W3*s := by
  calc
    12*A*V4 = A*(12*V4) := by grind only
    _ = (A*h)*(A*g)*s := by rw [hx]; grind only
    _ = 9*V3*W3*s := by rw [←hV,←hW]; grind only

theorem calibratedConstant :
    72*(7:Nat)^2*1300^2*5276209 = 414050*120^2*2297^2 := by decide

#print axioms exactOriginShift
#print axioms hingeVolumeCleared
end LQG.SpinFoam.MetricCostRapidity

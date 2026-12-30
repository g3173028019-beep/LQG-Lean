import Lean
namespace LQG.SpinFoam.DynamicalBulkEdgeSplit
/-- Primitive even-force rows, last column the true two-edge boundary source. -/
private def rows : List (List Int) := [[-46644,15646,20494,13736,25342,10504,8888,31806,-4995],[7823,-11202,808,4187,1212,4591,5803,2424,0],[10247,808,-13626,4187,2020,7419,5399,4040,0],[13736,8374,8374,-27252,18878,0,0,18878,3379],[25342,2424,4040,18878,-32100,9182,10798,12120,-3379],[5252,4591,7419,0,4591,-12010,0,7419,0],[4444,5803,5399,0,5399,0,-11202,5803,0],[31806,4848,8080,18878,12120,14838,11606,-38564,-3379]]
private def inverse101 : List (List Int) := [[15,43,43,43,72,86,86,72],[72,30,86,72,43,43,43,43],[72,86,30,72,43,43,43,43],[43,43,43,15,72,86,86,72],[72,86,86,72,15,43,43,43],[43,43,43,43,72,30,86,72],[43,43,43,43,72,86,30,72],[72,86,86,72,43,43,43,15]]
private def vec : List Int := [-6708013679655139461611528287102,17171013789198271582762033473502,
 14202848757252002176256314093918,34801063720199680969602334832128,-4940008282061839210262953313745,
 9265101358320158961074122533305,9649650295844820281735902323585,-2024413809723960586723940300225,
 269100177475993618685350019683852]
private def dot (a b : List Int) : Int := ((a.zip b).map (fun ij => ij.1*ij.2)).sum
private def checkInv (i j : Nat) := (dot (rows.getD i []) (inverse101.map (fun h => h.getD j 0))) % 101 ==
  (if i==j then 1 else 0)
theorem exactEvenSolution :
  rows.all (fun h => dot h vec == 0) = true ∧
  (List.range 8).all (fun i => (List.range 8).all (checkInv i)) = true := by decide +kernel
private def d3 (a b c d e f g h i : Int) : Int := a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
private def v4 : Int :=
 114*d3 454 542 834 542 512 847 834 847 806-
 599*d3 599 542 834 485 512 847 636 847 806+
 485*d3 599 454 834 485 542 847 636 834 806-
 636*d3 599 454 542 485 542 512 636 834 847
theorem allTranslationsLift : v4 % 1009 = 973 := by decide +kernel

private def n (a : List Int) := dot a [5,3,2,1]
private def G (a b : List Int) := 3900*dot a b-101*n a*n b
private def forbidden (a b c : List Int) : Int :=
 d3 (G a a) (G a b) (G a c) (G b a) (G b b) (G b c) (G c a) (G c b) (G c c)
theorem linkSubdivisionsAreNotAllSpacelike :
 let a : List Int := [3,3,3,3]; let b : List Int := [3,2,1,0]
 800*forbidden [2,2,2,2] [2,1,0,0] [2,1,1,0] = -3*(4*3900)^3 ∧
 5850*(G a a*G b b-(G a b)^2) = -29*(9*3900)^2 := by decide +kernel

/- Signed force on the new host of each old curved area. -/
open Lean.Grind
variable {K : Type} [CommRing K]
theorem spokeSum (p t m a : K) : (a-p)+(m-a) = m-p ∧
   ((t-p)^2+(p-a)^2-(t-a)^2)=2*(t-p)*(a-p) ∧
   ((m-t)^2+(m-a)^2-(t-a)^2)=2*(m-t)*(m-a) := by
 constructor
 · grind only
 · constructor <;> grind only
theorem physicalCount (k : Int) :
 24*k-(60*k-24)+(50*k-36)-(15*k-14)+(k-1)=1 := by grind only
#print axioms exactEvenSolution
#print axioms allTranslationsLift
end LQG.SpinFoam.DynamicalBulkEdgeSplit

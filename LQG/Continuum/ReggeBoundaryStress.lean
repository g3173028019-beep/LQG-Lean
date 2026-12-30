import Init.Grind

namespace LQG.Continuum.ReggeBoundaryStress

-- Vertex labels: 1=A,2=B,3=C,4..7=V1..V4. All four-coordinate
-- entries have denominator 6720; all self-stress entries denominator 2520.
def coords : List (List Int) :=
  [[0,0,0,0],[0,0,0,0],[0,0,6720,0],[0,0,0,6720],
   [105,6720,1680,2240],[105,-6720,2240,1344],
   [-105,-6720,4480,3360],[-105,6720,5040,1920]]

def stress : List (Nat × Nat × Int) :=
  [(1,2,1678),(1,3,1211),(1,4,-1086),(1,5,-630),(1,6,-1086),(1,7,-630),
   (2,3,3397),(2,4,-2730),(2,5,-2310),(2,6,-2730),(2,7,-2310),
   (3,4,-1224),(3,5,-2100),(3,6,-1224),(3,7,-2100),
   (4,5,2520),(4,7,2520),(5,6,2520),(6,7,2520)]

def pt (i k : Nat) : Int := (coords.getD i []).getD k 0

def force (i k : Nat) : Int := stress.foldl (fun acc e =>
  let u := e.1
  let v := e.2.1
  let z := e.2.2*(pt u k-pt v k)
  if i==u then acc+z else if i==v then acc-z else acc) 0

theorem balancedAtEveryVertex :
  stress.length=19 ∧ (List.range 7).all (fun i =>
    (List.range 4).all (fun k => decide (force (i+1) k=0))) = true := by decide +kernel

def axialMinor (t x u y : Rat) := t*y-x*u

theorem independentTetrahedralAnchors :
    axialMinor (1/64) 1 (1/64) (-1)= -1/32 ∧
    axialMinor (1/64) (-1) (-1/64) (-1)= -1/32 ∧
    axialMinor (-1/64) (-1) (-1/64) 1= -1/32 := by decide +kernel

theorem coarseRimHessianCancels :
  (-204288/583:Rat)+19920837888/53621425-1940736/91975=0 := by decide +kernel

end LQG.Continuum.ReggeBoundaryStress

import Init.Grind

namespace LQG.Continuum.EPRLAllMetricBoundaryResponse

/-! Equilibrium of the actual seven-vertex Dirichlet rigidity matrix in
all four coordinate directions. Distinct column scalings and the invertible
Lorentz metric cancel from the left-null test. -/
def points : List (List Int) :=
 [[0,0,0,0],[0,0,12,0],[0,0,0,210],[1,1,3,70],
  [1,-1,4,42],[-1,-1,8,105],[-1,1,9,60]]

def stress : List (Nat × Nat × Int) :=
 [(0,1,1678),(0,2,1211),(0,3,-1086),(0,4,-630),(0,5,-1086),(0,6,-630),
  (1,2,3397),(1,3,-2730),(1,4,-2310),(1,5,-2730),(1,6,-2310),
  (2,3,-1224),(2,4,-2100),(2,5,-1224),(2,6,-2100),
  (3,4,2520),(3,6,2520),(4,5,2520),(5,6,2520)]

def coord (i k : Nat) : Int := (points.getD i []).getD k 0
def force (v k : Nat) : Int := (stress.map fun (i,j,w) =>
  if v=i then w*(coord i k-coord j k)
  else if v=j then w*(coord j k-coord i k) else 0).sum

theorem equilibrium : (List.range 7).all (fun v =>
  (List.range 4).all fun k => decide (force v k=0))=true := by decide +kernel

def incident (v : Nat) : Int := (stress.map fun (i,j,w) =>
 if v=i ∨ v=j then w else 0).sum

theorem weightedValences : (List.range 7).map incident=[-543,-5005,-2040,0,0,0,0] := by decide +kernel

def mark : Rat := -315/16
theorem markNormalization : (2520:Rat)*(-1/128)=mark ∧ mark≠0 ∧
  (1/2:Rat)/mark*2520 = -64 := by decide +kernel

/-- Once a quadratic response vanishes on the 18 flat tangent directions,
its polarization with any remaining direction vanishes by semidefiniteness:
the linear polynomial m*t+b cannot be nonnegative on the whole field unless m=0. -/
theorem semidefiniteCross (m b : Rat) (allT : ∀ t : Rat, 0≤m*t+b) : m=0 := by
  by_cases hm : m=0
  · exact hm
  · have h:=allT ((-1-b)/m)
    have h' : m*((-1-b)/m)=-1-b := by grind
    grind

theorem cancelledRimPair (q : Rat) : 2520*q+2520*(-q)=0 := by grind
theorem allRimResponses : ([2520,2520,2520,2520]:List Int)=
  (stress.drop 15).map fun e => e.2.2 := by decide +kernel

end LQG.Continuum.EPRLAllMetricBoundaryResponse

import Init.Grind

namespace LQG.Continuum.ReggeFixedMarkVacuum

-- The origin label 0 is the actual free interior vertex. Each tetrahedral link
-- facet is joined to it to form a spacetime simplex.
def cells : List (List Nat) :=
  [[0,1,2,4,5],[0,2,3,4,5],[0,1,3,4,5],
   [0,1,2,5,6],[0,2,3,5,6],[0,1,3,5,6],
   [0,1,2,6,7],[0,2,3,6,7],[0,1,3,6,7],
   [0,1,2,4,7],[0,2,3,4,7],[0,1,3,4,7]]

def hinges : List (Nat × Nat) :=
  [(1,2),(1,3),(2,3),(1,4),(1,5),(1,6),(1,7),(2,4),(2,5),(2,6),(2,7),
   (3,4),(3,5),(3,6),(3,7),(4,5),(5,6),(6,7),(4,7)]

def valence (e : Nat × Nat) : Nat :=
  (cells.filter fun s => s.contains e.1 && s.contains e.2).length

theorem fullVacuumStarIncidence :
    cells.length=12 ∧ hinges.length=19 ∧
    hinges.foldl (fun n e => n+valence e) 0=72 ∧
    hinges.all (fun e => decide (3 ≤ valence e)) = true ∧
    valence (4,6)=0 ∧ valence (5,7)=0 := by decide +kernel

theorem unexpandedBoundaryRim :
    -4*(1/512:Rat)*(1/32+1/512)= -17/65536 := by decide +kernel

theorem mixedDeterminantBernstein (a b c t : Rat) :
    a+b*t+c*t^2 =
    a*(1-t)^2+2*((4*(a+b/2+c/4)-a-(a+b+c))/2)*t*(1-t)+(a+b+c)*t^2 := by grind

theorem zeroProjectedAreaDerivative (t z x : Rat) :
    (t+x*z)-(t^3/6)*x=t+x*(z-t^3/6) := by grind

theorem fixedBoxCloses :
    (1/10^55:Rat)+(1/10^6)*(1/10^32)<1/10^32 ∧ (1/10^6:Rat)<1 := by decide +kernel

end LQG.Continuum.ReggeFixedMarkVacuum

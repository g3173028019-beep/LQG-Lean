import LQG.Continuum.EPRLUncutRefinedGeometryReadout

namespace LQG.Continuum.EPRLFiveSeedRefinement

open LQG.Continuum.EPRLUncutRefinedGeometryReadout

abbrev Edge := Nat × Nat
def pairs : List Edge := (List.range 12).flatMap fun i =>
 ((List.range 12).filter fun j=>decide (i<j ∧ overlap i j=3)).map fun j=>(i,j)
def seeds : List Edge := [(0,1),(0,2),(1,2),(3,4),(6,7)]
def anchored (known : List Edge) (i : Nat) : Bool :=
 decide (2≤(known.filter (fun e=>decide (e.1=i ∨ e.2=i))).length)
def step (known : List Edge) : List Edge :=
 pairs.filter fun e=>known.contains e || anchored known e.1 || anchored known e.2
def grow : Nat → List Edge
| 0 => seeds
| n+1 => step (grow n)
theorem shapeBootstrap : seeds.length=5 ∧ pairs.length=24 ∧ grow 5=pairs := by decide +kernel

theorem maxSpin (seed boundary first top : Rat)
    (s : first≤2*seed+boundary) (h : top≤2*first+boundary) :
    top≤4*seed+3*boundary := by grind

theorem trueNormals :
  1/10000000<(5636635883827200/6109875988008532298773 : Rat) ∧
  1/10000000<(316936211727974400/6705726458775624074371 : Rat) :=
 by decide +kernel

end LQG.Continuum.EPRLFiveSeedRefinement

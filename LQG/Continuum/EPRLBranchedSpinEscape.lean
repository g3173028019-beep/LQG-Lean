import Init.Grind

namespace LQG.Continuum.EPRLBranchedSpinEscape

/-! Local S₁ plus cyclic Schatten assignment on all possible primal/dual
tetrahedron high-link graphs; the marked links must be a matching and
the complement a nonempty cycle.  Checks operate directly on every
subgraph of the actual four inner tetrahedron nodes of a simplex. -/
abbrev Edge := Nat × Nat
def edge : List Edge := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
def graph (p : Nat) : List Edge :=
 (edge.zipIdx.filter (fun z=>p.testBit z.2)).map Prod.fst
def deg (es : List Edge) (i : Nat) := (es.filter (fun e=>decide (e.1=i ∨ e.2=i))).length
def admiss (es : List Edge) : Bool :=
 !es.isEmpty && (List.range 4).all (fun i=>decide (deg es i≠1))
def matchCycle (g m : List Edge) : Bool :=
 m.all g.contains && (List.range 4).all (fun i=>decide (deg m i≤1 ∧
      (deg g i=0 ∨ deg (g.filter (fun e=> !m.contains e)) i=2)))
theorem everyLocalTopology :
 (List.range 64).all (fun s=>
    !(admiss (graph s)) || (List.range 64).any (fun c=>matchCycle (graph s) (graph c)))=true :=
 by decide +kernel

/-- A quadrangle plus opposite nuclear diagonals. Both diagonals occur
in each of four tree factors; each cross edge in exactly one. -/
def diagonals : List Edge := [(0,2),(1,3)]
def crossEdges : List Edge := [(0,1),(1,2),(2,3),(0,3)]
def treeList := crossEdges.map (fun e=> e :: diagonals)
theorem treeWeights :
 diagonals.all (fun d=>decide ((treeList.filter (fun t=>t.contains d)).length=4))=true ∧
 crossEdges.all (fun d=>decide ((treeList.filter (fun t=>t.contains d)).length=1))=true ∧
 (2:Rat)<3 ∧ (1/2:Rat)*4<3 := by decide +kernel

def histogram : List (Int × Nat) :=
 [(-14,1),(-9,4),(-8,15),(-4,18),(-3,60),(-2,45),(0,19),(1,28),(2,240),
  (3,41),(4,42),(5,39),(6,224),(7,24),(8,12),(9,32),(11,1)]
theorem enumeratedBudget :
 (histogram.map Prod.snd).sum=845 ∧
 ((histogram.filter (fun z=>decide (0<z.1))).map Prod.snd).sum=683 :=
 by decide +kernel

theorem curvedShellPower (f b e p : Int) (h:e-f-b=p) :
 f-e+(b-1) = -p-1 := by omega

end LQG.Continuum.EPRLBranchedSpinEscape

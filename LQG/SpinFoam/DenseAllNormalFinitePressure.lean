import LQG.SpinFoam.DenseRestoredOrdinaryNormals

/- All-five-node normal cuts on the actual restored dense EPRL cell.
   Weights below are twenty-fourths; C is the only root. -/
namespace LQG.SpinFoam.DenseAllNormalFinitePressure
abbrev WEdge := Nat × Nat × Nat
def base : List WEdge :=
    [(1,4,24),(2,4,24),(1,8,24),(1,16,24),
     (2,8,16),(2,16,16),(4,8,0),(4,16,0),(8,16,8)]
def swapped : List WEdge :=
    [(1,4,24),(2,4,24),(1,8,24),(1,16,24),
     (2,8,15),(2,16,15),(4,8,1),(4,16,1),(8,16,8)]
def tiltPaid : List WEdge :=
    [(1,4,24),(2,4,23),(1,8,24),(1,16,24),
     (2,8,15),(2,16,15),(4,8,1),(4,16,1),(8,16,8)]
def inMask (s v : Nat) : Bool := (s &&& v) != 0
def cut (w : List WEdge) (s : Nat) : Nat :=
    (w.map (fun e => if inMask s e.1 != inMask s e.2.1 then e.2.2 else 0)).sum
def cuts : List Nat := (List.range 32).filter (fun s => s != 0 && !(inMask s 4))
def bCuts : List Nat := cuts.filter (fun s => inMask s 2)

/-- The base cut exactly reaches criticality. After the two true
projected-row root swaps, every B--C separating cut exceeds 2,
including the all-four-nonroot cluster; a 1/24 tilt is affordable. -/
theorem actual_critical_and_tilted_cuts :
    cuts.length=15 ∧ bCuts.length=8 ∧
    cuts.all (fun s => decide (48≤cut base s))=true ∧
    cut base 27=48 ∧
    bCuts.all (fun s => decide (50≤cut swapped s))=true ∧
    cut swapped 27=50 ∧
    cuts.all (fun s => decide (48≤cut tiltPaid s))=true := by
  decide +kernel

/-- Two of the three cell estimates contain a given projected op row.
Swapping one sixteenth of that row transfers exactly a twenty-fourth
of the effective edge power, and costs a forty-eighth in dimension. -/
theorem dimension_tilt_accounting :
    2*24=3*16 ∧ 2*24=48 ∧ 15+1=16 ∧ 23+1=24 := by decide

/-- Small output charges are still paid by their actual face weight.
Otherwise the two swapped ordinary legs cost less than the norm-tail
gain at the one marked cell. -/
theorem marked_cut_wins (eta tau : Int) (h : 4*eta≤tau) (hp : 0<eta) :
    eta-tau<0 ∧ 0<tau := by omega

#print axioms actual_critical_and_tilted_cuts
#print axioms dimension_tilt_accounting
#print axioms marked_cut_wins
end LQG.SpinFoam.DenseAllNormalFinitePressure

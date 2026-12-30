import LQG.Geometry.SimplexMetricSpectrum

/-! Real A5 relabeling on the physical five-site four-half-spin space.
Factor permutation traces are taken cyclewise, including the relabeling of
the four slots at the returning site, not just permutation of five qubits. -/
namespace LQG.Continuum.EPRLSimplexShapeSymmetry
open LQG.Geometry.SimplexMetricSpectrum (edges)
abbrev P := List Nat
def permutations (ls : P) : Nat → List P
 | 0 => [[]]
 | k+1 => ls.flatMap fun x => (permutations (ls.erase x) k).map (x :: ·)
def even (g : P) := ((edges.filter (fun (i,j) => g[i]!>g[j]!)).length)%2==0
def group := (permutations (List.range 5) 5).filter even
def step (g : P) (a : Nat) : Nat → Nat
 | 0 => a
 | k+1 => g[step g a k]!
def orbit (g : P) (a : Nat) := ((List.range 5).map (step g a)).eraseDups
def fixCount (g : P) := ((List.range 5).filter (fun i => g[i]! == i)).length

-- On the returning site's A4 action on dimers, a nontrivial 3-cycle
-- fixes exactly one of the four neighboring slots and has trace −1.
-- The identity and the double swaps both have trace 2.
def character (g : P) : Int := (List.range 5).foldl (fun h i =>
  let o := orbit g i
  if o.all (fun a => i≤a) then
    let f := ((List.range 5).filter fun a => a != i && step g a o.length == a).length
    h * (if f == 1 then -1 else 2)
  else h) 1
def inferred (g : P) : Int := match fixCount g with
  | 5 => 32 | 1 => 8 | _ => 2

theorem physicalCharacter :
    group.length=60 ∧ (group.filter (fun g=>fixCount g == 5)).length=1 ∧
    (group.filter (fun g=>fixCount g == 1)).length=15 ∧
    (group.filter (fun g=>fixCount g == 2)).length=20 ∧
    (group.filter (fun g=>fixCount g == 0)).length=24 ∧
    group.all (fun g => character g == inferred g)=true ∧
    (group.map character).sum=240 := by decide +kernel

/-- No possible nontrivial proper A5 normal union of conjugacy classes
has order dividing 60. Two distinct involutions therefore also exclude
an injective two-dimensional special-unitary representation. -/
def normalSize (m : Nat) := ([15,20,12,12].zipIdx).foldl (fun n (s,k) =>
    if m/(2^k)%2==1 then n+s else n) 1
theorem noProperNormalSize :
    (List.range 16).all (fun m => let n:=normalSize m
      60%n != 0 || n==1 || n==60)=true := by decide +kernel

/-- The 30 actual common-edge comparisons are in one even orbit.
The representative is the shared face of sites 0 and 1, marked by
the remaining missing simplex vertex 2; reversing sites is harmless. -/
def comparisons := edges.flatMap fun (i,j) =>
  ((List.range 5).filter fun k=>k != i && k != j).map fun k=>(i,j,k)
def comparisonOrbit := (group.map (fun g=>
  let i:=g[0]!; let j:=g[1]!; (min i j,max i j,g[2]!))).eraseDups
theorem physicalTransitivity :
    comparisons.length=30 ∧ comparisonOrbit.length=30 ∧
    comparisons.all comparisonOrbit.contains=true := by decide +kernel

end LQG.Continuum.EPRLSimplexShapeSymmetry

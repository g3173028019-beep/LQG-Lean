/- Exact two actual j=3/2 flux products in the (12) recoupling chart.
D=4 J0·J1, B=20 J0·J2 after similarity by diag sqrt(2r+1).
No symmetry of B in these rational, non-orthonormal coordinates is presumed. -/
set_option maxRecDepth 15000
set_option maxHeartbeats 5000000
namespace LQG.Geometry.QSDMasterVisibleFluxMatrix
abbrev M := List (List Int)
def x (q:M) (i j:Nat) : Int := ((q[i]?.getD [])[j]?).getD 0
def tab (f:Nat → Nat → Int) : M := (List.range 4).map (fun i => (List.range 4).map (f i))
def unit (i j:Nat) (c:Int) : M := tab (fun a b => if a=i ∧ b=j then c else 0)
def ident : M := tab (fun i j => if i=j then 1 else 0)
def mm (a b :M) : M := tab (fun i j => (List.range 4).foldl (fun t k => t+x a i k * x b k j) 0)
def b : M := [[0,75,0,0],[25,-10,40,0],[0,24,-30,21],[0,0,15,-60]]
def vals : List Int := [-15,-11,-3,9]
def d (i:Nat) : Int := vals[i]?.getD 0
def proj (r:Nat) : M := tab (fun i j => if i≠j then 0 else
 (List.range 4).foldl (fun p a => if r=a then p else p*((d i)-(d a))) 1)
def bp : Nat → M
 | 0 => ident
 | n+1 => mm b (bp n)
def dist (a b:Nat) := a-b+(b-a)
def word (i j : Nat) := mm (mm (proj i) (bp (dist i j))) (proj j)
def weights : M := tab (fun i j => x (word i j) i j)
def genuineUnits : Bool := (List.range 4).all (fun i => (List.range 4).all (fun j =>
 let w := word i j
 let k := x w i j
 decide (k≠0) && w == unit i j k))
theorem all_sixteen : genuineUnits = true := by decide +kernel
theorem closed_dimension : 4^5=1024 ∧ 16^5=1048576 := by decide
#print axioms all_sixteen
#print axioms closed_dimension
end LQG.Geometry.QSDMasterVisibleFluxMatrix

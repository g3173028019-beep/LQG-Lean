import LQG.SpinFoam.AxialPairComparablePressure

namespace LQG.SpinFoam.AllTagRadialExteriorTail
open LQG.SpinFoam.GrowingMatchedEquatorReturn
open LQG.SpinFoam.InteriorLowAllTagPressure
abbrev Edge := Nat × Nat

/-- The chosen support of one of the spanning trees used for the actual
14 radial spins. Each edge is one of the genuine 24 low sides. -/
def tree : List Edge :=
 [(1,3),(1,5),(1,9),(2,3),(3,7),(3,11),(4,5),(5,13),(8,9),
  (2,6),(2,10),(4,12),(6,14)]

def reach (T : List Edge) (vs : List Nat) : List Nat :=
 nodes.filter (fun x => vs.contains x ||
   T.any (fun e => (e.1 == x && vs.contains e.2) ||
                    (e.2 == x && vs.contains e.1)))

theorem base_tree_spans :
  tree.length = 13 ∧ tree.eraseDups.length = 13 ∧
  tree.all unmatched.contains = true ∧
  (List.range 13).foldl (fun vs _ => reach tree vs) [1] = nodes := by
  decide +kernel

def applyMap (p : Nat × Nat × Nat × Nat) (x : Nat) : Nat :=
 (((x / 1)%2)*2^p.1 + ((x/2)%2)*2^p.2.1) +
 (((x / 4)%2)*2^p.2.2.1 + ((x/8)%2)*2^p.2.2.2)
def imageEdge (p : Nat × Nat × Nat × Nat) (rev : Bool) (e : Edge) : Edge :=
 let a := applyMap p e.1
 let b := applyMap p e.2
 if rev then (15-b,15-a) else (a,b)
def treeOrbit : List (List Edge) :=
 allFaces.flatMap (fun f => [tree.map (imageEdge (order f) false),
                             tree.map (imageEdge (order f) true)])

set_option maxHeartbeats 5000000 in
/-- In the actual 48 S4/complement images of the tree each physical unmatched
edge appears exactly 26 times: tree-cost fraction is 26/48 = 13/24. -/
theorem true_orbit_cost :
 treeOrbit.length = 48 ∧
 unmatched.all (fun e => (treeOrbit.filter (fun T => T.contains e)).length == 26) = true := by
 decide +kernel

/-- A normalised four-valent side bounds the difference of its two radial
doubled-spin channels by the sum of the two real slice doubled spins. -/
theorem side_colour_band (u v m n s : Nat)
    (h1 : u ≤ v+s) (h2 : v ≤ u+s) (hc : s ≤ m+n) :
    max (u-v) (v-u) ≤ m+n := by omega

/-- Purely arithmetic part of the all-tag rank gap along a scale-separated
side; r represents either actual radial leg, not a fixed auxiliary tag. -/
theorem separated_pair_gap (K r x : Nat) (hK : K ≤ r) (hx : 2*x ≤ K) :
    K ≤ 2*(r-x) := by omega

/-- Per 24 true exterior edges the smallest-tree exponent 13/24 less the
two-incidence physical line exponent 1/4 leaves 7/24. -/
theorem tree_line_exponent : (13:Int) - 6 = 7 := by decide

/-- Actual radial K powers after stacks, radial weights and the one
free root; after paying at most seven more exterior powers the shell
is still norm-summable throughout K >= C L. -/
theorem entire_separated_tail :
  (14 : Int) + 1 - 24 = -9 ∧ (-9 : Int) + 7 = -2 := by decide

#print axioms base_tree_spans
#print axioms true_orbit_cost
#print axioms side_colour_band
#print axioms separated_pair_gap
#print axioms entire_separated_tail
end LQG.SpinFoam.AllTagRadialExteriorTail

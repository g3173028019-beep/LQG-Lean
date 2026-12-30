/- A rigid 4-regular closed spin-network core and its actual four-spin-3/2
  source geometry. The new graph replaces one star by two coupled stars via
  two distinct internal routes, one through a planar fixed-intertwiner node.
  The magnetic chart is similar to the orthonormal pair-coupling chart.
  All conclusions here are finite algebra; the QSD-Master identification is
  in notes/geometry/qsd-master-physical-refinement.md. -/
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000
namespace LQG.Geometry.QSDRefinedPhysicalGeometry

def ns := List.range 10
def nbr : List (List Nat) :=
 [[1,3,8,9],[0,3,4,5],[5,7,8,9],[0,1,4,7],[1,3,6,8],
  [1,2,7,9],[4,7,8,9],[2,3,5,6],[0,2,4,6],[0,2,5,6]]
def adj (u : Nat) := nbr[u]?.getD []
def triangleCount (u:Nat) :=
 ((adj u).flatMap (fun v => (adj u).filter (fun w => (adj v).contains w))).length / 2
def degreeRegular : Bool := ns.all (fun i => (adj i).length == 4 &&
  !(adj i).contains i && (adj i).all (fun j => (adj j).contains i) &&
  (adj i).eraseDups.length == 4)
def col0 := ns.map triangleCount
-- Invariant color refinement via rank in the fixed sorted signature list.
def col (cs : List Nat) (u:Nat) := cs[u]?.getD 99
def hist (xs : List Nat) := (List.range 10).map xs.count
def signature (cs:List Nat) (u:Nat) := col cs u :: hist ((adj u).map (col cs))
def keySig (xs:List Nat) := (xs.headD 99) :: hist xs.tail
def rank (x:List Nat) : List (List Nat) → Nat
 | [] => 99
 | a::as => if keySig a == x then 0 else 1+rank x as
def refinement (cs:List Nat) (keys:List (List Nat)) :=
 ns.map (fun u => rank (signature cs u) keys)
def keys1 :=
 [[1,1,1,1,2],[1,1,1,2,2],[1,1,2,2,2],[2,1,1,1,2],
  [2,1,1,2,2],[2,1,2,2,2]]
def col1 := refinement col0 keys1
def keys2 :=
 [[0,1,1,2,4],[1,0,1,3,4],[1,1,1,4,5],[2,0,3,4,4],
  [3,1,1,2,4],[4,0,1,4,5],[4,1,2,3,5],[4,1,2,4,5],[5,1,4,4,4]]
def col2 := refinement col1 keys2
def keys3 :=
 [[0,1,1,3,5],[1,0,2,4,5],[1,0,2,4,6],[2,1,1,7,8],
  [3,0,4,6,7],[4,1,1,3,6],[5,0,1,7,8],[6,1,3,4,8],
  [7,2,3,5,8],[8,2,5,6,7]]
def col3 := refinement col2 keys3
theorem closed_rigid_certificate :
 degreeRegular = true ∧ col0 = [1,2,2,2,2,2,1,1,1,1] ∧
 col1 = [1,5,3,4,4,4,0,2,1,1] ∧ col2 = [2,8,4,7,5,6,0,3,1,1] ∧
 col3 = [3,9,5,8,6,7,0,4,1,2] ∧ col3.eraseDups.length=10 := by decide +kernel

def oldExt := [1,3,8,9]
-- Only original neighbors 8,9 change attachment to 10; 6--9 survives.
def fineNbr : List (List Nat) :=
 [[1,3,10,11],[0,3,4,5],[5,7,8,9],[0,1,4,7],[1,3,6,8],
  [1,2,7,9],[4,7,8,9],[2,3,5,6],[10,2,4,6],[10,2,5,6],
  [8,9,0,11],[0,10]]
def fadj (u:Nat) := fineNbr[u]?.getD []
def fns := List.range 12
-- Vertex 11 has, in addition to the shown two distinct neighbors, a fixed
-- nonzero-spin loop: its four tangent germs are coplanar.
theorem true_refinement :
 (fns.all (fun i => (fadj i).all (fun j => (fadj j).contains i))) = true ∧
 ((List.range 11).all (fun i => (fadj i).eraseDups.length == 4)) = true ∧
 fadj 11 = [0,10] ∧
 ((fadj 0).filter (· < 10)) ++ ((fadj 10).filter (fun i => i<10 && i != 0)) = oldExt := by decide +kernel

abbrev Mat := List (List Int)
def ids := List.range 4
def ix (q:Mat) (i j:Nat) : Int := ((q[i]?.getD [])[j]?).getD 0
def tab (f : Nat → Nat → Int) : Mat := ids.map (fun i => ids.map (f i))
def mul (a b:Mat) : Mat := tab (fun i j => (ids.map (fun k => ix a i k*ix b k j)).sum)
def d : List Int := [-15,-11,-3,9]
def dg (i:Nat) := d[i]?.getD 0
def b : Mat := [[0,75,0,0],[25,-10,40,0],[0,24,-30,21],[0,0,15,-60]]
def c := tab (fun i j => (dg i-dg j)*ix b i j)
-- The true signed cubic is c/(80 i); hence its square is -c²/6400.
def q2 := tab (fun i j => -(ix (mul c c) i j))
theorem actual_cubic :
 c = [[0,-300,0,0],[100,0,-320,0],[0,192,0,-252],[0,0,180,0]] ∧
 q2 = [[30000,0,-96000,0],[0,91440,0,-80640],[-19200,0,106800,0],
       [0,-34560,0,45360]] := by decide +kernel
theorem volume_power_changes_area :
 ix q2 0 2 ≠ 0 ∧ (dg 0-dg 2)*ix q2 0 2 ≠ 0 := by decide +kernel

-- Matrix element of A⊗I+I⊗B. Old matched basis r maps to (r,r).
-- The exact zero off the diagonal is independent of volume normalization,
-- functional calculus, or local matrix coefficients, even over another ring.
def krEntry {R:Type} [Add R] [Zero R]
  (a b : Nat → Nat → R) (i j k l : Nat) : R :=
 (if j=l then a i k else 0) + (if i=k then b j l else 0)
theorem compressed_sum_diagonal {R:Type} [Add R] [Zero R] 
 (a b:Nat → Nat → R) {r s:Nat} (h:r≠s) (hz:(0:R)+0=0) :
 krEntry a b r r s s = 0 := by simp [krEntry,h,hz]
theorem actual_refined_leak :
 krEntry (ix q2) (ix q2) 2 0 0 0 = -19200 ∧
 krEntry (ix q2) (ix q2) 0 2 0 0 = -19200 ∧
 krEntry (ix q2) (ix q2) 2 2 0 0 = 0 := by decide +kernel

-- Dimension and norm signatures for the physical up-to-two-arc preparations.
theorem dimensions : 4^10=1048576 ∧ 4^11=4194304 ∧
 (4^9)*4=4^10 ∧ (4^9)*16=4^11 := by decide
#print axioms closed_rigid_certificate
#print axioms true_refinement
#print axioms actual_cubic
#print axioms volume_power_changes_area
#print axioms compressed_sum_diagonal
#print axioms actual_refined_leak
end LQG.Geometry.QSDRefinedPhysicalGeometry

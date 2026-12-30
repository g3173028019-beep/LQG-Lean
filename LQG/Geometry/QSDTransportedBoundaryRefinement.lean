/- Fixed-j projection of true transported boundary geometry is derived by
the two-end SU(2) vector-operator argument in the accompanying note.
The finite leaf checks the actual pair-flux matrices, their matching
compression pattern, and a nonzero path-difference leakage. The integer
chart is related to the physical chart by positive diagonal similarity. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
namespace LQG.Geometry.QSDTransportedBoundaryRefinement
abbrev M := List (List Int)
def ids := List.range 4
def ix (q:M) (i j:Nat) : Int := ((q[i]?.getD [])[j]?).getD 0
def tab (f : Nat → Nat → Int) : M := ids.map (fun i => ids.map (f i))
def b1 : M := [[0,75,0,0],[25,-10,40,0],[0,24,-30,21],[0,0,15,-60]]
def d : List Int := [-15,-11,-3,9]
-- 20 J_ext·J_internal2 = −20 C_j I − 5 D − B1.
def b2 : M := tab (fun i j =>
 (if i=j then -75-5*(d[i]?.getD 0) else 0)-ix b1 i j)
theorem two_routes :
 b2 = [[0,-75,0,0],[-25,-10,-40,0],[0,-24,-30,-21],[0,0,-15,-60]] := by decide +kernel

-- Physical actual fixed-spin transport = −(1/1500)(B⊗B) at j=3/2.
-- Orthogonal chart conversion affects entries but preserves diagonal and
-- zero/nonzero statements. Match compression samples diagonal tensor pairs.
def direct (i j k l:Nat) := -(ix b1 i k * ix b1 j l)
def indirect (i j k l:Nat) := -(ix b2 i k * ix b2 j l)
def matchDirect := tab (fun i k => direct i i k k)
def matchIndirect := tab (fun i k => indirect i i k k)
theorem match_paths_identical :
 matchDirect = matchIndirect ∧
 matchDirect = [[0,-5625,0,0],[-625,-100,-1600,0],
 [0,-576,-900,-441],[0,0,-225,-3600]] := by decide +kernel
theorem path_difference_leaks :
 direct 0 1 1 1 - indirect 0 1 1 1 = 1500 ∧
 direct 0 0 1 1 - indirect 0 0 1 1 = 0 := by decide +kernel
-- A fixed positive diagonal change of chart multiplies opposite bond
-- entries inversely; the orthonormal bond squares are these products.
theorem physical_bonds :
 (List.range 3).map (fun r => ix b1 (r+1) r * ix b1 r (r+1)) =
 [1875,960,315] := by decide +kernel
-- Diagonal comparison is chart-independent: under common denominators
-- the physical coarse cross product is b1/20, fine is matchDirect/1500.
-- No single real scalar could simultaneously repair r=1 and r=2.
theorem no_common_scale_ratio :
 ix matchDirect 1 1 * ix b1 2 2 ≠
 ix matchDirect 2 2 * ix b1 1 1 := by decide +kernel
#print axioms two_routes
#print axioms match_paths_identical
#print axioms path_difference_leaks
#print axioms physical_bonds
#print axioms no_common_scale_ratio
end LQG.Geometry.QSDTransportedBoundaryRefinement

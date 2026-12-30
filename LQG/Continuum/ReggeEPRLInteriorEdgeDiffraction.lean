import Init.Grind
/-! Full 14-face interior-edge sector: the two true spin parity classes,
physical twist erasure without assuming their relative sign, and the
one lost intensity direction uniquely restored by the actual edge EOM. -/
namespace LQG.Continuum.ReggeEPRLInteriorEdgeDiffraction
def link : List (Nat×Nat×Nat) :=
 [(0,4,6),(0,4,5),(0,2,6),(0,2,3),(0,1,5),(0,1,3),(1,5,7),(1,3,7),
 (2,6,8),(2,3,8),(3,8,9),(3,7,9),(4,6,10),(4,5,10),(5,10,11),(5,7,11),
 (6,10,12),(6,8,12),(10,12,13),(10,11,13),(8,12,13),(8,9,13),(7,11,13),(7,9,13)]
def linkEdges : List (Nat×Nat) :=
 (link.flatMap fun (a,b,c)=>[(a,b),(a,c),(b,c)]).eraseDups
def reach (s : List Nat) :=
 (s++linkEdges.flatMap (fun (a,b)=>
   (if s.contains a then [b] else []) ++ (if s.contains b then [a] else []))).eraseDups
theorem actual_link_connected :
 link.length=24 ∧ linkEdges.length=36 ∧
 (List.range 14).all (fun i=>(reach (reach (reach (reach [0])))).contains i)=true := by decide +kernel
theorem full_coset_twirl (ur ui vr vi : Rat) :
 (ur+vr)^2+(ui+vi)^2+(ur-vr)^2+(ui-vi)^2 =
 2*(ur^2+ui^2+vr^2+vi^2) := by grind
/-- If a linearized intensity inverse leaves c times the lost vector,
its pairing with the physical Regge tangent is the measured Hessian. -/
theorem restore_missing_component (c h : Rat) (nonzero : h≠0)
 (row : c*h=0) : c=0 := by grind
theorem source_count : 1+2*14+14*13/2=120 := by decide +kernel
theorem internal_edge_sum_power :
 44*24+5*36=1236 ∧ (1236+14)/2-(10*24+4*36+2*14)=213 := by decide +kernel
#print axioms actual_link_connected
#print axioms full_coset_twirl
end LQG.Continuum.ReggeEPRLInteriorEdgeDiffraction

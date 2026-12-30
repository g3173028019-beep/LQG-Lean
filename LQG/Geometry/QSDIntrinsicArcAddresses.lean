/- Vertex addresses are specified by genuine pairs of nested QSD arcs at each old star,
with no added planar marks. Enumerate all graph permutations, and independently count
the spin-3/2 invariant tensor permutations via exact SU(2) weight multiplicities. -/
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
namespace LQG.Geometry.QSDIntrinsicArcAddresses
def insertAtAll (x:Nat) : List Nat → List (List Nat)
 | [] => [[x]]
 | a::as => (x::a::as) :: (insertAtAll x as).map (fun r => a::r)
def perms : List Nat → List (List Nat)
 | [] => [[]]
 | a::as => (perms as).flatMap (insertAtAll a)
def verts := [0,1,2,3,4]
def allP := perms verts
def get (p:List Nat) (i:Nat) := p[i]?.getD 5
def dirs : List (List Nat) := [[1,2],[0,3],[0,1],[0,2],[0,1]]
def pair (i:Nat) := dirs[i]?.getD []
def matchRow (p:List Nat) (i:Nat) : Bool :=
 (pair i).all (fun j => (pair (get p i)).contains (get p j))
def dst (p:List Nat) := (verts.filter (fun i => !(matchRow p i))).length
def hist (n:Nat) := (allP.filter (fun p => dst p == n)).length
theorem routing : verts.map (fun i => (dirs.filter (fun z => z.contains i)).length) =
 [4,3,2,1,0] ∧ (List.range 6).map hist = [1,0,6,20,37,56] := by decide +kernel
def mag : List Int := [-3,-1,1,3]
def weights : List Nat → List Int
 | [] => [0]
 | k::ks => mag.flatMap (fun m => (weights ks).map (fun y => m*(Int.ofNat k)+y))
def chi (cycles:List Nat) : Int :=
 Int.ofNat ((weights cycles).count 0) - Int.ofNat ((weights cycles).count 2)
theorem su2_multiplicity_trace :
 [[1,1,1,1],[2,1,1],[2,2],[3,1],[4]].map chi = [4,0,4,1,0] := by decide +kernel
def pw (p:List Nat) : Nat → Nat → Nat
 | 0, i => i
 | n+1, i => get p (pw p n i)
def size (p:List Nat) (v:Nat) : Nat :=
 ([1,2,3,4,5].find? (fun n => pw p n v == v)).getD 6
def first (p:List Nat) (v:Nat) := verts.all (fun n => decide (v ≤ pw p n v))
def localTrace (p:List Nat) (v:Nat) : Nat :=
 let l:=size p v
 let nbr:=verts.filter (fun w => w != v)
 let fixed:=(nbr.filter (fun w => pw p l w == w)).length
 if fixed == 4 then 4 else if fixed == 1 then 1 else if fixed == 0 &&
   nbr.all (fun w => pw p (2*l) w == w) then 4 else 0
def tensorTrace (p:List Nat) :=
 (verts.filter (first p)).foldl (fun a v => a*localTrace p v) 1
def inversions (p:List Nat) :=
 verts.foldl (fun a i => a+(verts.filter (fun j => decide (i<j ∧ get p i > get p j))).length) 0
def evenP := allP.filter (fun p => inversions p % 2 == 0)
def oddP := allP.filter (fun p => inversions p % 2 == 1)
theorem raw_diffeo_multiplicity : evenP.length=60 ∧ oddP.length=60 ∧
  (evenP.map tensorTrace).sum=2160 ∧ (oddP.map tensorTrace).sum=0 ∧
 2160/60=36 ∧ 2160/120=18 := by decide +kernel
#print axioms routing
#print axioms su2_multiplicity_trace
#print axioms raw_diffeo_multiplicity
end LQG.Geometry.QSDIntrinsicArcAddresses

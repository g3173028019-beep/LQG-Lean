/- True five-ray chirotope, exact incidence rank, universal vector channels,
and actual five-spin-1 Gauss/triplet multiplicities. -/
set_option maxHeartbeats 4000000
namespace LQG.Geometry.QSDValenceFiveOrientation
abbrev V:=Int×Int×Int
abbrev M:=List (List Int)
def rays : List V := [(1,0,0),(0,1,0),(0,0,1),(-1,-1,-1),(1,2,-1)]
def ray (i:Nat) := rays[i]?.getD (0,0,0)
def det (a b c:V) := a.1*(b.2.1*c.2.2-b.2.2*c.2.1) -
 a.2.1*(b.1*c.2.2-b.2.2*c.1)+a.2.2*(b.1*c.2.1-b.2.1*c.1)
def sign (x:Int) : Int := if x>0 then 1 else if x<0 then -1 else 0
def wedges : List (Nat×Nat) :=
 [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]
def incidence : M :=
 wedges.map (fun e=>(List.range 5).map (fun k=>sign (det (ray e.1) (ray e.2) (ray k))))
def A : M :=
 [[0,0,1,-1,-1],[0,-1,0,1,-1],[0,1,-1,0,1],[0,1,1,-1,0],
  [1,0,0,-1,1],[-1,0,1,0,-1],[-1,0,-1,1,0],[1,-1,0,0,-1],
  [-1,1,0,1,0],[1,-1,-1,0,0]]
theorem true_orientation : incidence=A := by decide +kernel
def ix (a:M) (i j:Nat) : Int := ((a[i]?.getD [])[j]?).getD 0
def product (r s t:Nat) (a b:M) : M :=
 (List.range r).map (fun i=>(List.range t).map (fun j=>
  ((List.range s).map (fun k=>ix a i k*ix b k j)).sum))
def inv : M := [[0,2,1,1,1],[0,1,1,1,0],[-1,0,-1,1,0],
 [-1,1,0,1,0],[-1,-1,-1,0,0]]
def eye (n:Nat) : M := (List.range n).map (fun i=>
 (List.range n).map (fun j=>if i=j then 1 else 0))
theorem incidence_rank_five :
 product 5 5 5 inv (A.take 5)=eye 5 := by decide +kernel
def nulls : M :=
 [[0,1,1,0,1,1,0,0,0,0],[0,1,0,1,1,0,1,0,0,0],
 [-1,-2,-1,0,-1,0,0,1,0,0],[1,0,0,-1,1,0,0,0,1,0],
 [-1,-1,-1,1,-1,0,0,0,0,1]]
theorem universal_vector_channels :
 product 5 10 5 nulls A = (List.replicate 5 (List.replicate 5 0)) ∧
 nulls.map (fun row=>row.drop 5)=eye 5 ∧
 (List.range 10).all (fun k=>nulls.any (fun row=>row[k]?.getD 0 != 0))=true := by decide +kernel

def weights : Nat → List Int
 | 0 => [0]
 | n+1 => ([-1,0,1]:List Int).flatMap (fun x=>(weights n).map (x+·))
def multiplicity (s:Nat) := (weights 5).count (Int.ofNat s) -
 (weights 5).count (Int.ofNat (s+1))
theorem actual_gauss_triplet :
 multiplicity 0=6 ∧ multiplicity 1=15 ∧
 10*(6+15)=210 ∧ 210-6=204 ∧ 210-12=198 ∧
 5*15=75 ∧ 36*3^8=236196 := by decide +kernel
#print axioms true_orientation
#print axioms incidence_rank_five
#print axioms universal_vector_channels
#print axioms actual_gauss_triplet
end LQG.Geometry.QSDValenceFiveOrientation

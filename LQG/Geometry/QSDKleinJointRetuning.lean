/- Surrounding four-ray tetrahedron: the true orientation is preserved by
the transitive Klein double transpositions; any equal-spin pair exchange
phase squares to one on a singlet with equal opposite-pair cut spin.
The Euclidean wedge matrix recovers every *full* germ difference once
the scalar block vanishes by this symmetry. -/
namespace LQG.Geometry.QSDKleinJointRetuning
abbrev V := Int×Int×Int
def rays : List V := [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
def r (i:Nat) := rays[i]?.getD (0,0,0)
def det (a b c:V) : Int :=
 a.1*(b.2.1*c.2.2-b.2.2*c.2.1) -
 a.2.1*(b.1*c.2.2-b.2.2*c.1) + a.2.2*(b.1*c.2.1-b.2.1*c.1)
def sg (x:Int) : Int := if x>0 then 1 else if x<0 then -1 else 0
def eps (i j k:Nat) := sg (det (r i) (r j) (r k))
def ids := List.range 4
def klein : List (List Nat) := [[0,1,2,3],[1,0,3,2],[2,3,0,1],[3,2,1,0]]
def atP (p:List Nat) (i:Nat) := p[i]?.getD 4
theorem true_klein_orientation :
 klein.all (fun p=>ids.all (fun i=>ids.all (fun j=>ids.all (fun k=>
 eps (atP p i) (atP p j) (atP p k)==eps i j k)))) = true ∧
 ids.all (fun i=>ids.all (fun j=>klein.any (fun p=>atP p i==j)))=true := by decide +kernel
theorem orientation_null_each_slot :
 ids.all (fun i=>ids.all (fun j=>
 (ids.map (fun k=>eps i j k)).sum==0))=true := by decide +kernel

open Lean.Grind
theorem double_exchange (n:Nat) : (-1:Int)^n * (-1:Int)^n=1 := by
 induction n with
 | zero => decide
 | succ n ih =>
   rw [Int.pow_succ]
   grind
-- Euclidean wedge order (01),(02),(03),(12),(13),(23);
-- rows 5,4,3 with signs −,+,− decode F1−F0,F2−F0,F3−F0.
def wedges : List (Nat×Nat) := [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]
abbrev M := List (List Int)
def A:M := wedges.map (fun p=>ids.map (fun k=>eps p.1 p.2 k))
def decode:M := [[0,0,0,0,0,-1],[0,0,0,0,1,0],[0,0,0,-1,0,0]]
def ix (a:M) (i j:Nat) : Int := ((a[i]?.getD [])[j]?).getD 0
def prod (r s t:Nat) (a b:M) : M :=
 (List.range r).map (fun i=>(List.range t).map (fun j=>
 ((List.range s).map (fun k=>ix a i k*ix b k j)).sum))
theorem decode_full_differences :
 prod 3 6 4 decode A=[[-1,1,0,0],[-1,0,1,0],[-1,0,0,1]] := by decide +kernel

-- Algebraic dual relation: when the same L completes both Euclidean
-- forward words, L* applied to the prescribed readout is the exact
-- common adjoint solution, regardless of the ranks of the two maps.
theorem common_adjoint {S Y Z:Type}
 (eStar dStar:Y→S) (lStar:Z→Y) (bStar bpStar:Z→S)
 (he:∀ z,bStar z=eStar (lStar z))
 (hd:∀ z,bpStar z=dStar (lStar z)) (z:Z) :
 eStar (lStar z)=bStar z ∧ dStar (lStar z)=bpStar z :=
 ⟨(he z).symm,(hd z).symm⟩
#print axioms true_klein_orientation
#print axioms orientation_null_each_slot
#print axioms double_exchange
#print axioms decode_full_differences
#print axioms common_adjoint
end LQG.Geometry.QSDKleinJointRetuning

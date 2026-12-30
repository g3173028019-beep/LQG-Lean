/- Actual scalar point-sector Wilson color recurrence and the noncommutation
of two initial normalization Grams for distinct overlapping loop pairs. -/
set_option maxHeartbeats 6000000
namespace LQG.Geometry.QSDOverlappingWilsonComposition
def lift (xs:List Nat) := List.zipWith (·+·) (0::xs) (xs++[0])
def row : Nat → List Nat
 | 0 => [1]
 | n+1 => lift (row n)
def normNumer (n:Nat) := ((row n).map (fun x=>x*x)).sum
theorem two_wilson_steps :
 row 1=[1,1] ∧ row 2=[1,2,1] ∧ normNumer 1=2 ∧ normNumer 2=6 ∧
 normNumer 2 > 2^2 := by decide +kernel
theorem finite_return_weights :
 (List.range 9).map normNumer = [1,2,6,20,70,252,924,3432,12870] := by decide +kernel

def ds : List Int := [-15,-11,-3,9]
def d (i:Nat) := ds[i]?.getD 0
def bs : List (List Int) := [[0,75,0,0],[25,-10,40,0],[0,24,-30,21],[0,0,15,-60]]
def b (i j:Nat) := ((bs[i]?.getD [])[j]?).getD 0
-- The two actual initial Gram corrections at the common stars are
-- D⊗D/225 and B⊗B/5625. This is their commutator with denominators cleared.
def gramCommNumer (i j k l:Nat) :=
 (d i*d j-d k*d l)*b i k*b j l
theorem inequivalent_overlapping_grams :
 gramCommNumer 0 1 1 1 = -33000 ∧ gramCommNumer 0 1 1 1 ≠ 0 := by decide +kernel
-- At j=2 both actual color changes can be applied safely (j−1≥1).
-- From 4 times the true J0·J2 recoupling coefficient at r=1 we have
-- B01 B10=24*8, and the rational chart entries B01=24, B11=-2.
theorem safe_spin_two_gram_comm :
 ((-24:Int)*(-20)-(-20)*(-20))*24*(-2) = -3840 ∧
 (24:Int)*8=192 := by decide +kernel
def first : List (Nat×Nat) := [(0,1),(1,3),(0,3)]
def second : List (Nat×Nat) := [(0,1),(1,5),(2,5),(2,8),(0,8)]
def nbr : List (List Nat) :=
 [[1,3,8,9],[0,3,4,5],[5,7,8,9],[0,1,4,7],[1,3,6,8],
  [1,2,7,9],[4,7,8,9],[2,3,5,6],[0,2,4,6],[0,2,5,6]]
theorem actual_overlap :
 ((first++second).all (fun e=>(nbr[e.1]?.getD []).contains e.2))=true ∧
 first.filter second.contains=[(0,1)] := by decide +kernel
-- At j=2, after two distinct cycles share one edge, that common edge
-- has doubled color 2,4,6 and each singly hit other germ has color 3,5.
-- The coupled pair must then have odd doubled spin, not the old even r.
theorem intersecting_pair_parity :
 ([2,4,6] : List Nat).all (fun i =>
   ([3,5] : List Nat).all (fun j => (i+j)%2==1)) = true ∧
 (4+4)%2=0 := by decide +kernel
#print axioms two_wilson_steps
#print axioms finite_return_weights
#print axioms inequivalent_overlapping_grams
#print axioms safe_spin_two_gram_comm
#print axioms actual_overlap
#print axioms intersecting_pair_parity
end LQG.Geometry.QSDOverlappingWilsonComposition

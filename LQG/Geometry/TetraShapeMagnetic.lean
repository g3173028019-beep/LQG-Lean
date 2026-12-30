import LQG.Geometry.CollectiveHaarGrasps
/-! Full irreducible four-half-spin geometry is a two-dimensional singlet
qubit. Integer certificates connect a real orthogonal spin basis to the
actual magnetic Haar projector and to all three pair-singlet measurements
and the oriented triple grasp. Magnetic masks enumerate all 16 states,
not an assumed effective two-level truncation. -/
namespace LQG.Geometry.TetraShapeMagnetic
open LQG.Geometry.GeneralSpinorGaussNorm
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def bit (p i:Nat) := (p >>> i) &&& 1
def eps (p i j:Nat) : Int := (bit p j:Int)-(bit p i:Int)
def S (p:Nat) := eps p 0 1*eps p 2 3
def T (p:Nat) := eps p 0 2*eps p 1 3+eps p 0 3*eps p 1 2
def K (p q:Nat) := entry 2 ((List.range 4).map (fun j=>(bit p j == 1,bit q j == 1)))
def swap (p i j:Nat) := if bit p i=bit p j then p else p ^^^ ((1<<<i)+(1<<<j))
def cyc (p:Nat) := swap (swap p 0 1) 1 2
def ant (p:Nat) := swap (swap p 1 2) 0 1
inductive Ob | identity | pair (i j:Nat) | orient
def act (O:Ob) (f:Nat→Int) (p:Nat) : Int :=
  match O with
  | .identity=>f p
  | .pair i j=>f p-f (swap p i j)
  | .orient=>f (cyc p)-f (ant p)
def gram (O:Ob) (f g:Nat→Int) := ((List.range 16).map (fun p=>f p*act O g p)).sum
def row (O:Ob) := (gram O S S,gram O S T,gram O T S,gram O T T)

/-- 2K=3 S Sᵀ+T Tᵀ. The normalized degree-two Haar projector is K/6.
The identity holds even on all other magnetic weights. -/
theorem complete_grid : (List.range 16).all (fun p=>(List.range 16).all
    (fun q=> 2*K p q == 3*S p*S q+T p*T q))=true := by decide

theorem entry_complete (p q:Nat) (hp:p<16) (hq:q<16) :
    2*K p q=3*S p*S q+T p*T q := by
  have h:=List.all_eq_true.mp (List.all_eq_true.mp complete_grid p (List.mem_range.mpr hp)) q (List.mem_range.mpr hq)
  exact eq_of_beq h

/-- 'pair' represents 2P_singlet=I−swap. 'orient' represents 4Q/i
via the physical three-spin Pauli identity. The last row is antisymmetric
real; multiplying by i gives the Hermitian signed observable. -/
theorem actual_grams :
    row .identity=(4,0,0,12) ∧ row (.pair 0 1)=(8,0,0,0) ∧
    row (.pair 1 2)=(2,-6,-6,18) ∧ row (.pair 0 2)=(2,6,6,18) ∧
    row .orient=(0,-12,12,0) := by decide

/-- On the magnetic masks the chosen cycles and swaps actually have
the required action on all four bits (axis order 0,1,2; spectator 3). -/
theorem permutations : (List.range 16).all (fun p=>
    (bit (cyc p) 0,bit (cyc p) 1,bit (cyc p) 2,bit (cyc p) 3)==
      (bit p 1,bit p 2,bit p 0,bit p 3) &&
    (bit (ant p) 0,bit (ant p) 1,bit (ant p) 2,bit (ant p) 3)==
      (bit p 2,bit p 0,bit p 1,bit p 3))=true := by decide
#print axioms entry_complete
#print axioms actual_grams
end LQG.Geometry.TetraShapeMagnetic

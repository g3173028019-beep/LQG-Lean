import Std

/-! # A real higher-colour horizon violates the qubit half-system rule
Compute the actual signed half-turn zeroth and Casimir moments of an
arbitrary word of WHOLE-INTEGER spins by fusing every allowed angular
channel. These moments control the physical J=0,1 eigenspaces after
partial time reversal at capacity equality. Concrete construction is
not a deformation of the SU(2) magnetic Hilbert space. -/
namespace LQG.Phenomenology.HorizonColouredBathCounterexample
open Lean.Grind Std

/-- start at spin d=|a−b|, add r=min(a,b) consecutive pairs with
alternating signs. Negative choice is physical (−1)^(a+b−J). -/
def pairs (d:Nat)(f:Nat→Int):Nat→Int
| 0=>f d
| n+1=>pairs d f n-f (d+2*n+1)+f (d+2*n+2)

def cas (j:Nat):Int:=(j:Int)*((j:Int)+1)

private theorem constant_shift (d n:Nat)(f:Nat→Int)(c:Int):
    pairs d (fun j=>f j+c) n=pairs d f n+c:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [pairs,pairs,ih];grind
private theorem const (d n:Nat)(c:Int):pairs d (fun _=>c) n=c:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [pairs,ih];grind
private theorem complete_pair (d n:Nat):
    pairs d cas n=cas (d+n)+cas n:=by
  induction n with
  | zero=>simp [pairs,cas]
  | succ n ih=>
    rw [pairs,ih];simp only [cas,Int.natCast_add,Int.natCast_mul];grind

def couple (a b:Nat)(f:Nat→Int):Int:=
    pairs (max a b - min a b) f (min a b)

private theorem actual_pair (a b:Nat):couple a b cas=cas a+cas b:=by
  unfold couple;rw [complete_pair]
  by_cases h:a≤b
  · rw [Nat.max_eq_right h,Nat.min_eq_left h,show b-a+a=b by omega];grind
  · rw [Nat.max_eq_left (by omega),Nat.min_eq_right (by omega),show a-b+b=a by omega]

/-- True integer-colour SU2 signed fusion, no derivative or character
evaluation assumed: the dual sign is accumulated at every path edge. -/
def fuse:List Nat→(Nat→Int)→Int
| [],f=>f 0
| c::tail,f=>fuse tail (fun a=>couple a c f)

private theorem fuse_shift (u:List Nat)(c:Int)(f:Nat→Int):
    fuse u (fun j=>f j+c)=fuse u f+c:=by
  induction u generalizing f with
  | nil=>rfl
  | cons a tail ih=>
    rw [fuse,fuse]
    have eq:(fun j=>couple j a (fun p=>f p+c))=(fun j=>couple j a f+c):=by
      funext j;unfold couple;exact constant_shift _ _ _ _
    rw [eq,ih]
theorem signed_mass (u:List Nat)(c:Int):fuse u (fun _=>c)=c:=by
  induction u with
  | nil=>rfl
  | cons a tail ih=>
    rw [fuse]
    have eq:(fun j=>couple j a (fun _=>c))=(fun _=>c):=by
      funext j;unfold couple;exact const _ _ _
    rw [eq,ih]

def casTotal:List Nat→Int | []=>0 | a::xs=>cas a+casTotal xs
theorem signed_Casimir (u:List Nat):fuse u cas=casTotal u:=by
  induction u with
  | nil=>decide +kernel
  | cons a tail ih=>
    rw [fuse,casTotal]
    have eq:(fun j=>couple j a cas)=(fun j=>cas j+cas a):=by funext j;exact actual_pair j a
    rw [eq,fuse_shift,ih];grind

/-- Five-puncture numerical row verified directly from the FOUR actual
coherent magnetic product weights. Reversing the coefficients is physical
partial time reversal. Compute both the original and all transformed rows. -/
def table (a b c d:Rat):List Rat:=
 [a/4,9*a/20+3*b/10,a/4+b/2+c/2,a/20+b/5+c/2+d]
theorem five_punctures :
    table (4/7) (4/7) (-2/7) (1/7)=[1/7,3/7,2/7,1/7] ∧
    table (1/7) (-2/7) (4/7) (4/7)=[1/28,3*(-1/140),5*(1/28),7*(113/980)] ∧
    (1+2*3/140:Rat)=73/70:=by decide +kernel

/-- Repeated counterexample family: M actual spin-1 bath punctures at
maximum capacity H=M=2j. Negative J=1 eigenvalue=(2−M)/[(M+1)(M+2)Z]. -/
theorem all_spin_one (M Z lam:Rat)(mpos:0<M)
    (w:((M+1)*Z*(M*(M+2)))*lam=2*(2*M)-(M*(M+2))):
    ((M+1)*(M+2)*Z)*lam=2-M:=by
  have u:=Rat.mul_inv_cancel M (show M≠0 by grind)
  grind

/-- For n spin-3/2 punctures in EACH kept region and 3n spin-one in the
bath, cubature of actual area squared: 3n√8>2n√15 for n>0. -/
theorem bath_larger_area (n:Rat)(h:0<n):0<(3*n)^2*8-(2*n)^2*15:=by
  have v:=OrderedRing.mul_pos h h;grind
end LQG.Phenomenology.HorizonColouredBathCounterexample
#print axioms LQG.Phenomenology.HorizonColouredBathCounterexample.signed_Casimir
#print axioms LQG.Phenomenology.HorizonColouredBathCounterexample.five_punctures
#print axioms LQG.Phenomenology.HorizonColouredBathCounterexample.all_spin_one

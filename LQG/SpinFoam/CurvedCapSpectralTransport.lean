import Lean

/- Exact intrinsic cap-coordinate witness and cleared spectral
   counting algebra for the ordinary uncut body-diagonal transfer.
   The Hilbert-space Bessel bound and Regge implicit branch are
   separate analytical arguments in the companion note. -/
namespace LQG.SpinFoam.CurvedCapSpectralTransport
open Lean.Grind

def weights : List Int := [5,3,2,1]
def bit (x i : Nat) : Int := Int.ofNat ((x / 2^i) % 2)
def dx (x y i : Nat) : Int := bit x i-bit y i

def length3900 (x y : Nat) : Int :=
  3900*((List.range 4).map (fun i => dx x y i * dx x y i)).sum -
    101*((List.range 4).map (fun i => dx x y i * weights.getD i 0)).sum^2

def edges : List (Nat × Nat) :=
  [(1,3),(2,6),(1,7),(4,5),(1,5),(2,7),(2,3),(8,9),
   (1,9),(2,10),(2,11),(4,12),(1,13),(2,14)]

def jac (i j : Nat) : Int :=
  let e := edges.getD i (0,0)
  let a := length3900 0 e.1
  let b := length3900 0 e.2
  let d := length3900 e.1 e.2
  if j+1=e.1 then b+d-a else if j+1=e.2 then a+d-b else 0

def inverse7 : List (List Int) :=
 [[3,0,0,0,0,0,4,0,0,0,0,0,0,0],
  [0,0,0,0,0,2,0,0,0,0,0,0,0,0],
  [0,0,0,0,0,0,6,0,0,0,0,0,0,0],
  [3,0,0,4,3,0,4,0,0,0,0,0,0,0],
  [2,0,0,0,2,0,5,0,0,0,0,0,0,0],
  [0,1,0,0,0,4,0,0,0,0,0,0,0,0],
  [2,0,5,0,0,0,5,0,0,0,0,0,0,0],
  [6,0,0,0,0,0,1,2,5,0,0,0,0,0],
  [2,0,0,0,0,0,5,0,4,0,0,0,0,0],
  [0,0,0,0,0,4,0,0,0,2,0,0,0,0],
  [0,0,0,0,0,1,0,0,0,0,5,0,0,0],
  [4,0,0,3,4,0,3,0,0,0,0,3,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,0,6,0],
  [0,0,0,0,0,1,0,0,0,0,0,0,0,3]]

def inv (i k : Nat) : Int := (inverse7.getD i []).getD k 0

def product7 (i j : Nat) : Int :=
 ((List.range 14).map (fun k => inv i k * jac k j)).sum % 7

set_option maxHeartbeats 1000000 in
theorem exactPhysicalCapRankWitness :
  edges.length=14 ∧
  edges.all (fun e => decide (0<e.1 ∧ e.1<e.2 ∧ e.2<15) &&
    (e.1 &&& e.2 == e.1))=true ∧
  ((List.range 14).all (fun i => (List.range 14).all (fun j =>
    product7 i j == (if i=j then 1 else 0))))=true := by decide +kernel

def heron {R : Type} [CommRing R] (a b d : R) : R :=
  2*(a*b+a*d+b*d)-a*a-b*b-d*d

theorem squaredAreaChange {R : Type} [CommRing R] (a b d t : R) :
  heron (a+t) b d-heron a b d = 2*t*(b+d-a)-t*t := by
  unfold heron
  grind only

/-- If the rank-M part can contribute at most M and the rest at
    most N times delta, the finite-mode necessity is the exact
    cleared inequality below. -/
theorem meanRankCleared (N M scale a delta : Int)
    (h : N*a ≤ scale*M+N*delta) :
    N*(a-delta) ≤ scale*M := by
  have hh : N*(a-delta) = N*a-N*delta := by grind only
  omega

/-- In the older absolute-response version with all N singular
    values bounded by one and weak channels bounded by a/2. -/
theorem kyFanCountCleared (N M scale a : Int)
    (h : 2*N*a ≤ 2*M*scale+(N-M)*a) :
    N*a ≤ (2*scale-a)*M := by
  have hh : 2*N*a-(2*M*scale+(N-M)*a) =
      N*a-(2*scale-a)*M := by grind only
  omega

#print axioms exactPhysicalCapRankWitness
#print axioms meanRankCleared
end LQG.SpinFoam.CurvedCapSpectralTransport

import LQG.Canonical.CubicDustOrientedSingularChannel

/-! Actual completely occupied six-valent star, spin 1/2 on all six legs.
One auxiliary spin gives 35 magnetic coordinates, but *no* edge of the
homogeneous graph is removed. Exact rooted-coframe nonvanishing follows
from the certified signed resolvent numerators (see accompanying note). -/
namespace LQG.Canonical.CubicDustFundamentalStarExclusion
open LQG.Canonical.CubicDustOrientedSingularChannel

/-- x=(0,1), y=(2,3), z=(4,5) are pairs of OPPOSITE material edges.
They are not two symmetrized constituents of one edge. -/
def axis' (a : Nat) (v : V) :=
  plus (minus (D a 2 4 v) (D a 2 5 v)) (minus (D a 3 5 v) (D a 3 4 v))
def L' (v : V) := minus (axis' 0 v) (axis' 1 v)
def S' (s : Bool) (v : V) := plus (L' v) (mul (if s then 1 else -1) (axis' 6 v))
def X' (s : Bool) (v : V) := mul (-1) (S' s (S' s v))

def u : V := [0,0,0,0,0,0,-1,1,0,1,-1,0,0,0,0,0,1,-1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
def w : V := [-1,-1,1,1,0,1,0,0,0,0,0,0,-1,0,0,1,0,0,0,0,0,0,-1,0,0,-1,-1,0,1,0,0,1,0,0,0]
def r : V := [0,0,2,-2,0,0,-1,1,0,-1,1,0,0,0,0,0,-1,1,0,-1,1,0,0,0,0,2,-2,0,0,0,0,0,0,0,0]

/-- Three-conjugacy representatives: opposite-pair resultant spins
(0,0,0), (1,1,1), and (1,1,0). Axis permutations supply the other two. -/
theorem pairsAndVolume : L' u=mul 8 w ∧ L' w=mul (-12) u ∧
    L' r=mul 0 r ∧ minus (mul 2 (P 0 2 u)) u=r ∧
    dot u u=8 ∧ dot w w=12 ∧ dot r r=24 := by decide
theorem exchangeCharacters :
    P 0 1 u=mul (-1) u ∧ P 2 3 u=mul (-1) u ∧ P 4 5 u=mul (-1) u ∧
    P 0 1 w=w ∧ P 2 3 w=w ∧ P 4 5 w=w ∧
    P 0 1 r=r ∧ P 2 3 r=r ∧ P 4 5 r=mul (-1) r := by decide

def u1 : Bool → V
  | true => [0,0,0,0,0,0,-88,88,0,88,-88,0,0,0,0,0,152,-152,0,-152,152,0,0,0,0,0,0,0,0,-64,64,0,64,-64,0]
  | false => [0,0,0,0,0,0,-152,152,0,152,-152,0,0,0,0,0,88,-88,0,-88,88,0,0,0,0,0,0,0,0,64,-64,0,-64,64,0]
def w1 : Bool → V
  | true => [-96,-96,96,96,0,40,0,0,56,0,0,56,-40,-56,-56,168,0,0,-72,0,0,-72,-168,72,72,-112,-112,16,112,0,0,112,0,0,-16]
  | false => [-96,-96,96,96,0,168,0,0,-72,0,0,-72,-168,72,72,40,0,0,56,0,0,56,-40,-56,-56,-112,-112,16,112,0,0,112,0,0,-16]
def w2 : Bool → V
  | true => [-13056,-13056,13056,13056,0,4544,0,0,8512,0,0,8512,-4544,-8512,-8512,25536,0,0,-12480,0,0,-12480,-25536,12480,12480,-17024,-17024,3968,17024,0,0,17024,0,0,-3968]
  | false => [-13056,-13056,13056,13056,0,25536,0,0,-12480,0,0,-12480,-25536,12480,12480,4544,0,0,8512,0,0,8512,-4544,-8512,-8512,-17024,-17024,3968,17024,0,0,17024,0,0,-3968]
def r1 : Bool → V
  | true => [0,0,8,-8,0,0,-24,24,0,-24,24,0,0,40,-40,0,8,-8,0,8,-8,0,0,-24,24,24,-24,0,0,-8,8,0,-8,8,0]
  | false => [0,0,8,-8,0,0,8,-8,0,8,-8,0,0,-24,24,0,-24,24,0,-24,24,0,0,40,-40,24,-24,0,0,-8,8,0,-8,8,0]
def r2 : Bool → V
  | true => [0,0,-480,480,0,0,-1440,1440,0,-1440,1440,0,0,3360,-3360,0,736,-736,0,736,-736,0,0,-992,992,1888,-1888,0,0,-1184,1184,0,-1184,1184,0]
  | false => [0,0,-480,480,0,0,736,-736,0,736,-736,0,0,-992,992,0,-1440,1440,0,-1440,1440,0,0,3360,-3360,1888,-1888,0,0,-1184,1184,0,-1184,1184,0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem uCyclic (s : Bool) : X' s u=u1 s ∧
    X' s (u1 s)=minus (mul 176 (u1 s)) (mul 3648 u) := by
  cases s <;> decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem wCyclic (s : Bool) : X' s w=w1 s ∧ X' s (w1 s)=w2 s ∧
    X' s (w2 s)=minus (mul 176 (w2 s)) (mul 3648 (w1 s)) := by
  cases s <;> decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem rCyclic (s : Bool) : X' s r=r1 s ∧ X' s (r1 s)=r2 s ∧
    X' s (r2 s)=plus (minus (mul 100 (r2 s)) (mul 1408 (r1 s))) (mul 1024 r) := by
  cases s <;> decide

def gap (v : Bool→V) (i : Nat) : Int :=
  ((v true)[i]?).getD 0 - ((v false)[i]?).getD 0
/-- Every selected index has auxiliary down; u,w,r have auxiliary
up. Nonzero readouts require the genuine physical traceless coframe. -/
theorem rootNumeratorMoments :
    masks[29]?=some 84 ∧ masks[8]?=some 69 ∧ masks[13]?=some 81 ∧
    u[29]?=some 0 ∧ w[8]?=some 0 ∧ r[13]?=some 0 ∧
    gap u1 29= -128 ∧ gap w1 8=128 ∧ gap w2 8=20992 ∧
    gap r1 13=64 ∧ gap r2 13=4352 := by decide
theorem noCubicSignCancellation (t : Rat) (ht : 0<t) :
    0<(176+t)*128-20992 ∧ 0<(100+t)*64-4352 := by constructor <;> grind

#print axioms pairsAndVolume
#print axioms exchangeCharacters
#print axioms uCyclic
#print axioms wCyclic
#print axioms rCyclic
#print axioms rootNumeratorMoments
#print axioms noCubicSignCancellation
end LQG.Canonical.CubicDustFundamentalStarExclusion

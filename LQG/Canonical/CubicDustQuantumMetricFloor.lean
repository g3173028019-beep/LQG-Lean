import Std

namespace LQG.Canonical.CubicDustQuantumMetricFloor

/-! Universal three-edge Lie-envelope certificate. Use real anti-Hermitian
generators X=-iJ, so [X_x,X_y]=X_z and cyclically. Distinct edges commute.
Every monomial in the determinant calculation has at most two generators on
each edge. A single exact PBW interchange per edge therefore suffices. -/

abbrev W := List Nat
abbrev P := List (W × Int)

def prod (p q : P) : P := p.flatMap fun x => q.map fun y => (x.1++y.1,x.2*y.2)
def neg (p : P) : P := p.map fun x => (x.1,-x.2)
def mul3 (p q r : P) : P := prod (prod p q) r

def dot (i j : Nat) : P := (List.range 3).map fun a => ([3*i+a,3*j+a],1)
def A := dot 0 1
def B := dot 1 2
def C := dot 2 0
def K1 := dot 0 0
def K2 := dot 1 1
def K3 := dot 2 2

def T : P := [([0,4,8],1),([1,5,6],1),([2,3,7],1),
              ([2,4,6],-1),([1,3,8],-1),([0,5,7],-1)]

def leg (w : W) (i : Nat) : W := (w.filter fun x => x/3 == i).map fun x => x%3

/-- The encoded ordered PBW words of lengths 0,1,2 are disjoint, with
local index less than 16; the extra generator is the exact Lie bracket. -/
def orderLeg : W → List (Nat × Int)
  | [] => [(0,1)]
  | [x] => [(1+x,1)]
  | [x,y] => if x ≤ y then [(4+3*x+y,1)] else
      [(4+3*y+x,1),(1+(3-x-y),if x=2 ∧ y=0 then 1 else -1)]
  | _ => []

def num (w : W) : Int :=
  let a := orderLeg (leg w 0)
  let b := orderLeg (leg w 1)
  let c := orderLeg (leg w 2)
  (a.flatMap fun x => b.flatMap fun y => c.map fun z =>
    x.2*y.2*z.2*(Int.ofNat (1 <<< (15*(x.1+16*y.1+256*z.1))))).sum

def packed (p : P) : Int := (p.map fun x => x.2*num x.1).sum

/-- The right side comes from both three-cycles and all three transpositions
in ε_{abc} ε_{def}, with the noncommuting same-edge orders intact. -/
def rhs : P :=
  mul3 K1 K2 K3 ++ neg (mul3 K1 B B) ++ prod K1 B ++
  neg (mul3 K2 C C) ++ prod K2 C ++ neg (mul3 K3 A A) ++ prod K3 A ++
  mul3 A C B ++ mul3 B C A ++ prod T C ++ neg (prod C T) ++
  neg (prod K1 B) ++ neg (prod K1 B) ++ prod C A ++ prod A C

def detDiff := prod T T ++ neg rhs
def commDiff := T ++ prod A B ++ neg (prod B A)

def short (x : W × Int) : Bool :=
  (x.2 == 1 || x.2 == -1) && x.1.all (fun t => t < 9) &&
    (List.range 3).all (fun i => (leg x.1 i).length ≤ 2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem completeWordBudget :
    (detDiff++commDiff).all short = true ∧
      8*(detDiff++commDiff).length < 32768 := by decide +kernel

/- Base 32768 is collision-free for this equality by completeWordBudget:
each signed coefficient is strictly smaller in absolute value than one
base digit, and the least nonzero digit of a zero sum would divide by the
base. This is exact sparse coefficient arithmetic, not a modular hash. -/
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem universalDeterminant : packed detDiff = 0 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000 in
theorem universalTripleBracket : packed commDiff = 0 := by decide +kernel

theorem impossibleBudget (d : Rat) (hd : 0≤d) (tiny : d≤1/256) :
    26*d*d+204*d<1 := by
  have z := Rat.mul_nonneg hd (show 0≤1/256-d by grind)
  grind

/-- The exact twirled mutually perpendicular coherent-spin preparation has
pair moment j³+j²/4. Gauge purification changes no pair expectation. -/
theorem coherentPair (j : Rat) :
    3*(j/2)^2+2*(j/2)*(j*j-j/2)=j^3+j*j/4 := by grind

end LQG.Canonical.CubicDustQuantumMetricFloor

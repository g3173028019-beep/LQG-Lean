import Std

/-! Five-valent signed AL-volume doublet in the genuine exterior-plaquette
channel of the original HLL scalar. The quadratic cyclic identities refer
to the *dark* physical test, so no fourth roots or approximate eigenvalues
are used to certify its exact transition zero. -/
namespace LQG.Canonical.CubicDustOrientedSingularChannel

abbrev V := List Int
def masks : List Nat :=
  [7,11,19,35,67,13,21,37,69,25,41,73,49,81,97,14,22,38,70,26,42,74,50,82,98,28,44,76,52,84,100,56,88,104,112]
def sw (a b k : Nat) : Nat :=
  if k.testBit a=k.testBit b then k else k ^^^ (2^a+2^b)
def P (a b : Nat) (v : V) : V :=
  masks.map (fun k=>v[masks.idxOf (sw a b k)]?.getD 0)
def plus (v w : V) := List.zipWith (·+·) v w
def minus (v w : V) := List.zipWith (·-·) v w
def mul (a : Int) (v : V) := v.map (fun x=>a*x)
def dot (v w : V) : Int := (List.zipWith (·*·) v w).sum
def D (a b c : Nat) (v : V) :=
  minus (P a b (P b c v)) (P b c (P a b v))
def axis (a : Nat) (v : V) :=
  plus (minus (D a 2 3 v) (D a 4 3 v)) (minus (D a 4 5 v) (D a 2 5 v))
/-- Unshifted grasp, physical old and new legs only. The auxiliary spin
must not enter this measurement of the prepared input's AL volume. -/
def L (v : V) := plus (axis 0 v) (axis 1 v)
def shifted (s : Bool) (v : V) :=
  plus (L v) (mul (if s then 1 else -1) (axis 6 v))
def X (s : Bool) (v : V) := mul (-1) (shifted s (shifted s v))

def f : V := [0,0,-2,-2,4,0,1,1,-2,1,1,-2,0,0,0,0,1,1,-2,1,1,-2,0,0,0,-2,-2,4,0,0,0,0,0,0,0]
def g : V := [0,1,0,-1,0,0,0,0,0,-1,0,0,1,0,0,-1,0,1,0,0,0,0,0,0,0,1,0,0,-1,0,0,0,0,0,0]
/-- Twice the physical spin-one projection of the three-pair singlet,
with auxiliary up. Its eigenvalue for the unshifted signed Q² is 4. -/
def p : V := [0,2,0,-2,0,-1,0,1,0,-1,0,0,1,0,0,-1,0,1,0,-1,0,0,1,0,0,2,0,0,-2,0,0,0,0,0,0]
def b : V := [2,0,-2,0,0,-1,0,-1,0,1,0,0,1,0,0,-1,0,-1,0,1,0,0,1,0,0,0,2,0,0,0,0,-2,0,0,0]

theorem positivePhysicalDoublet : plus g (P 0 1 g)=p ∧
    L p=mul 8 b ∧ L b=mul (-8) p ∧
    dot p p=24 ∧ dot b b=24 ∧ dot p b=0 := by decide

def dark : V := minus p b
def xd : Bool → V
  | true => [-88,88,88,-88,0,0,0,144,-56,-144,0,56,0,56,-56,0,0,144,-56,-144,0,56,0,56,-56,200,-200,0,-200,0,112,200,-112,0,0]
  | false => [-184,184,184,-184,0,0,0,144,40,-144,0,-40,0,-40,40,0,0,144,40,-144,0,-40,0,-40,40,104,-104,0,-104,0,-80,104,80,0,0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem plusDarkCyclic : X true dark=xd true ∧
    X true (xd true)=minus (mul 116 (xd true)) (mul 1600 dark) ∧
    dot f dark=0 ∧ dot f (xd true)=0 := by decide
set_option maxRecDepth 32000 in
set_option maxHeartbeats 16000000 in
theorem minusDarkCyclic : X false dark=xd false ∧
    X false (xd false)=minus (mul 84 (xd false)) (mul 64 dark) ∧
    dot f dark=0 ∧ dot f (xd false)=0 := by decide

/-- Equal moduli in both oriented channels. If A is the real p-amplitude,
darkness makes the b-amplitude equal to A, not merely equal in modulus. -/
theorem equalOrientedWeight (A : Rat) :
    A*A+(-A)*(-A)=A*A+A*A ∧ (A+A)^2=2*(A*A+A*A) := by
  constructor <;> grind

#print axioms positivePhysicalDoublet
#print axioms plusDarkCyclic
#print axioms minusDarkCyclic
#print axioms equalOrientedWeight
end LQG.Canonical.CubicDustOrientedSingularChannel

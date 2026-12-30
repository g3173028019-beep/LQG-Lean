import Std.Tactic

/-! Actual four half-spin magnetic singlets, residual cyclic tetrahedral
averaging and the invariant two-pole dipole. No postulated qubit. -/
namespace LQG.Kinematics.KS.TetrahedralDipole
open Lean.Grind

def eps : Bool → Bool → Int
  | false,true => 1
  | true,false => -1
  | _,_ => 0

def p (a b c d : Bool) := eps a b*eps c d
def q (a b c d : Bool) := eps a c*eps b d

/-- All sixteen true magnetic components under the physical pair swaps. -/
theorem magnetic (a b c d : Bool) :
    p b a c d= -p a b c d ∧ q b a c d=q a b c d-p a b c d ∧
    p c b a d=p a b c d-q a b c d ∧ q c b a d= -q a b c d := by
  revert a b c d
  decide +kernel

variable {R : Type} [CommRing R]

def swap12 (x y : R) := (-x-y,y)
def swap13 (x y : R) := (x,-x-y)
def cycle (x y : R) := (y,-x-y)

theorem actual_cycle (x y : R) :
    swap12 (swap13 x y).1 (swap13 x y).2=cycle x y := by
  unfold swap12 swap13 cycle; dsimp; congr 1 <;> grind only

/-- Entries (pp,pq,qp,qq) under the simultaneous true U⊗U. -/
def doubleCycle (a b c d : R) := (d,-c-d,-b-d,a+b+c+d)

theorem fixed_matrix (a b c d : R) :
    doubleCycle a b c d=(a,b,c,d) ↔ d=a ∧ c= -a-b := by
  unfold doubleCycle
  simp only [Prod.mk.injEq]
  constructor
  · intro h; grind only
  · intro h; grind only

/-- In the invariant matrix [[a,b],[-a-b,a]], oriented upper and
lower graspings 4iQ are opposite; P12⊗P12 is the matched cut. -/
def north (a b : R) := (-a-2*b,2*a+b)
def south (a b : R) := (a+2*b,-2*a-b)
def matched (a b : R) := (a,-a-b)

theorem opposite (a b : R) :
    (north a b).1+(south a b).1=0 ∧ (north a b).2+(south a b).2=0 := by
  unfold north south; dsimp; constructor <;> grind only

theorem pulse_algebra (a b : R) :
    north (north a b).1 (north a b).2=(-3*a,-3*b) ∧
    matched (matched a b).1 (matched a b).2=(a,b) ∧
    (north (matched a b).1 (matched a b).2).1+
      (matched (north a b).1 (north a b).2).1=0 ∧
    (north (matched a b).1 (matched a b).2).2+
      (matched (north a b).1 (north a b).2).2=0 := by
  unfold north matched
  dsimp
  constructor
  · congr 1 <;> grind only
  constructor
  · congr 1 <;> grind only
  constructor <;> grind only

end LQG.Kinematics.KS.TetrahedralDipole

import Lean
/-!
Three complementary wedge pairs at a tetra give three alternating
blocks of two commuting appends. We count exact unit-weight vacuum
walks in this *actual contact-order graph*, not a six-branch tree.
-/
namespace LQG.Geometry.ALMDustGraphWordReturn
open Lean.Grind

structure Block where
  group : Nat
  x : Nat
  y : Nat
deriving DecidableEq, Repr
abbrev Word := List Block

def letters : List (Nat×Bool) :=
  [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]

def newBlock (g : Nat) (y : Bool) : Block :=
  if y then ⟨g,0,1⟩ else ⟨g,1,0⟩

def push (g : Nat) (y : Bool) : Word → Word
  | [] => [newBlock g y]
  | a::tail =>
    if a.group=g then
      (if y then {a with y:=a.y+1} else {a with x:=a.x+1}) :: tail
    else newBlock g y::a::tail

def pop (g : Nat) (y : Bool) : Word → Option Word
  | [] => none
  | a::tail =>
    if a.group != g then none
    else if y then
      if a.y=0 then none
      else if a.y=1 && a.x=0 then some tail
      else some ({a with y:=a.y-1}::tail)
    else
      if a.x=0 then none
      else if a.x=1 && a.y=0 then some tail
      else some ({a with x:=a.x-1}::tail)

def next (w : Word) : List Word :=
  letters.map (fun z => push z.1 z.2 w) ++
  letters.filterMap (fun z => pop z.1 z.2 w)

def depth (w : Word) : Nat := (w.map (fun a => a.x+a.y)).sum

/-- Symmetric adjacency, with six appends and all true terminal
deletions; reverse labels sharing a previous germ may not be swapped. -/
def rootWalks : Nat → Word → Nat
  | 0,w => if w.isEmpty then 1 else 0
  | n+1,w =>
    if depth w > n+1 then 0
    else ((next w).map (rootWalks n)).sum

theorem actualLocalDiamonds :
    push 0 true (push 0 false [])=push 0 false (push 0 true []) ∧
    push 1 true (push 0 false [])≠push 0 false (push 1 true []) ∧
    pop 0 true [⟨0,2,1⟩]=some [⟨0,2,0⟩] ∧
    pop 1 false [⟨0,2,1⟩]=none := by decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem actualVacuumMomentCounts :
    rootWalks 2 []=6 ∧ rootWalks 4 []=78 ∧ rootWalks 6 []=1314 := by decide

/-- Classical convolution of two centered semicircles gives extra
fourth and sixth free cumulants 2ab and 3ab(a+b), respectively. -/
theorem quadrantCumulants {R : Type} [CommRing R] (a b : R) :
    2*a^2+6*a*b+2*b^2=2*(a+b)^2+2*a*b ∧
    5*a^3+30*a^2*b+30*a*b^2+5*b^3 =
      5*(a+b)^3+6*(2*a*b)*(a+b)+3*a*b*(a+b) := by
  constructor <;> grind

theorem equalWedgeReturn {R : Type} [CommRing R] (a : R) :
    2*(6*a)^2+2*(3*a^2)=78*a^2 ∧
    5*(6*a)^3+12*(6*a)*(3*a^2)+3*(6*a^3)=1314*a^3 := by
  constructor <;> grind

/-- The coefficient of the fourth power in the root survival
probability, not the amplitude, includes the square of its second jet. -/
theorem probabilityFourth (s z : Rat) :
    (s/2)^2+2*((2*s^2+2*z)/24)=5*s^2/12+z/6 := by grind

end LQG.Geometry.ALMDustGraphWordReturn

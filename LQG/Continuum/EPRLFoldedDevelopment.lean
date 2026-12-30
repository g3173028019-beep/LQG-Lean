import Init.Grind

namespace LQG.Continuum.EPRLFoldedDevelopment

structure Wedge where
  chir : Rat
  enter : Rat
  leave : Rat

def boost (w : Wedge) : Rat := w.chir*(w.leave-w.enter)

def fanEnd : Rat → List Wedge → Rat
  | x, [] => x
  | x, w::ws => fanEnd (x+boost w) ws

def fanTurn : List Wedge → Rat
  | [] => 0
  | w::ws => boost w+fanTurn ws

theorem fanTelescopes (x : Rat) (ws : List Wedge) : fanEnd x ws=x+fanTurn ws := by
  induction ws generalizing x with
  | nil => simp only [fanEnd,fanTurn]; grind
  | cons w rest ih =>
    simp only [fanEnd,fanTurn]
    rw [ih]
    grind

def axis (s c x : Rat) : Rat := s*x+c

theorem facetMatching (s c t a b : Rat) : axis s c a=axis t (c+s*a-t*b) b := by
  unfold axis; grind

theorem firstSeparation (x y : Rat) :
  (x+y)-x*(1+x*y)=y*(1-x^2) := by grind

theorem lastSeparation (x y : Rat) :
  (3*x+x^3)*(1+x*y)-(x+y)*(1+3*x^2)=(1-x^2)*(2*x-y*(1+x^2)) := by grind

def jumps : List Int :=
  [-1,1].flatMap fun x => [-1,1].flatMap fun y => [-1,1].map fun z => x+y+z

theorem onlyTwoFlatLastLengths :
  jumps.length=8 ∧ jumps.all (fun j => decide (j.natAbs=1 ∨ j.natAbs=3)) = true := by decide +kernel

end LQG.Continuum.EPRLFoldedDevelopment

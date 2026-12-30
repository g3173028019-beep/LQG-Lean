import Std

namespace LQG.Canonical.CubicDustThermalCount

/-- A trivalent spanning tree, rooted at a leaf, has at most two
children after orienting toward the root. The Bool at each node
is the required parity after the off-tree edges have been set. -/
inductive Tree where
  | leaf (b : Bool)
  | one (b : Bool) (sub : Tree)
  | two (b : Bool) (left right : Tree)

def total : Tree → Bool
  | .leaf b => b
  | .one b t => Bool.xor b (total t)
  | .two b t u => Bool.xor b (Bool.xor (total t) (total u))

/-- Local parity at every trivalent vertex, with the root bit
temporarily kept as an edge to the exterior. -/
inductive Flow : Tree → Bool → Prop where
  | leaf (b : Bool) : Flow (.leaf b) b
  | one (b : Bool) {t : Tree} {p : Bool} :
      Flow t p → Flow (.one b t) (Bool.xor b p)
  | two (b : Bool) {t u : Tree} {p q : Bool} :
      Flow t p → Flow u q → Flow (.two b t u) (Bool.xor b (Bool.xor p q))

theorem loadForced {t : Tree} {p : Bool} (h : Flow t p) : p = total t := by
  induction h with
  | leaf b => rfl
  | one b h ih => simp [total, ih]
  | two b hl hr il ir => simp [total, il, ir]

theorem loadExists (t : Tree) : Flow t (total t) := by
  induction t with
  | leaf b => exact Flow.leaf b
  | one b t ih => exact Flow.one b ih
  | two b t u il ir => exact Flow.two b il ir

theorem closedParity (t : Tree) : Flow t false ↔ total t = false := by
  constructor
  · intro h
    exact (loadForced h).symm
  · intro h
    simpa [h] using loadExists t

/-- Doubled spin n=2j gives n <= 2 sqrt(j(j+1)) < n+1. -/
theorem areaBracket (n : Nat) :
    n*(n+2)=n^2+2*n ∧ n*(n+2)+1=(n+1)^2 := by
  constructor <;> grind

def admissible (a b c : Nat) : Bool :=
  decide (a+b ≥ c ∧ a+c ≥ b ∧ b+c ≥ a ∧ (a+b+c)%2=0)

def internalHalf : List Nat := [0,2]

def halfNodeAssignments : List (Nat × Nat × Nat) :=
  internalHalf.flatMap (fun i => internalHalf.flatMap (fun j =>
    internalHalf.filterMap (fun k => if admissible i j k then some (i,j,k) else none)))

/-- For every original spin one half: five independent bulk
intertwiners at a cubic node and two at a planar dark node. -/
theorem localSpinHalf :
    halfNodeAssignments.length=5 ∧ internalHalf.length=2 := by decide

end LQG.Canonical.CubicDustThermalCount

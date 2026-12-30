import Std

namespace LQG.Canonical.CubicDustVolumeReadoutWork

/-- For a binary projective volume readout, u and v are the two
positive diagonal energies; x+iy is its off-diagonal form element.
Current, unread-measurement work and signed conditional imbalance
appear in this exact two-channel Gram determinant. -/
theorem currentGram (u v x y : Rat) :
    (u+v+2*x)*(u+v-2*x) - (2*y)^2 - (u-v)^2 =
      4*(u*v-(x^2+y^2)) := by grind

/-- Readout conjugation exchanges two positive-energy directions.
A rank-one two-state form can saturate the current bound even for
arbitrarily unequal input and conjugated energies. -/
theorem rankOneEquality (a b : Rat) :
    (a*a)*(b*b) - (a*b)^2 = 0 := by grind

/-- A leaf is the unnormalized nonnegative final channel energy.
Internal nodes are independent absent/present sign decisions, NOT
independent quantum states or independent cell-energy operators. -/
inductive Tree where
  | leaf : Nat → Tree
  | split : Tree → Tree → Tree

def weight (s f : Nat) : Tree → Nat
  | .leaf e => e
  | .split l r => s*weight s f l + f*weight s f r

def noSign (s : Nat) : Tree → Nat
  | .leaf e => e
  | .split l _ => s*noSign s l

def oneSign (s f : Nat) : Tree → Nat
  | .leaf _ => 0
  | .split l r => s*oneSign s f l + f*noSign s r

def multiSign (s f : Nat) : Tree → Nat
  | .leaf _ => 0
  | .split l r =>
    s*multiSign s f l + f*(oneSign s f r + multiSign s f r)

/-- Exact subset partition: singletons enter with a positive weight
even if all multi-sign energies depend arbitrarily on the mask.
Natural energies include all rational finite arrays after scaling. -/
theorem maskPartition (s f : Nat) (g : Tree) :
    weight s f g = noSign s g + oneSign s f g + multiSign s f g := by
  induction g with
  | leaf e => simp [weight, noSign, oneSign, multiSign]
  | split l r il ir =>
    simp only [weight, noSign, oneSign, multiSign, il, ir, Nat.mul_add]
    omega

theorem singletonsSurvive (s f : Nat) (g : Tree) :
    oneSign s f g ≤ weight s f g := by
  rw [maskPartition]
  omega

def survive (q : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => (1-q)*survive q n

def budget (q : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => budget q n+q

def credit (q : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => (1-q)*credit q n+q*budget q n

/-- A subtraction-free correction to the Bernoulli union bound for
the other signs in one Hamiltonian patch when 0 ≤ q ≤ 1. -/
theorem survivalIdentity (q : Rat) (n : Nat) :
    survive q n=1-budget q n+credit q n := by
  induction n with
  | zero => simp [survive, budget, credit] <;> grind
  | succ n ih => simp only [survive, budget, credit, ih]; grind

end LQG.Canonical.CubicDustVolumeReadoutWork

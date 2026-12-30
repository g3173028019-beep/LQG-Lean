import Std

namespace LQG.Canonical.CubicDustBrownDomainAudit

def walk {V : Type} (p : V → V) (n : Nat) (x : V) : V :=
  match n with
  | 0 => x
  | n + 1 => p (walk p n x)

/-- Covectors at a translation-invariant physical point transform with the
same pullback. If two orbit neighbours agree, the entire cyclic orbit agrees. -/
theorem propagate {V E : Type} (p : V → V) (T : E → E) (F : V → E)
    (cov : ∀ x, F (p x) = T (F x))
    (i : V) (h : F (p i) = F i) (n : Nat) : F (walk p n i) = F i := by
  have fixed : T (F i) = F i := (cov i).symm.trans h
  induction n with
  | zero => rfl
  | succ n ih =>
    change F (p (walk p n i)) = F i
    rw [cov, ih, fixed]

/-- A single local nonzero symplectic readout and a zero distant readout
already separate the physical differentials. Full linear independence is
neither used here nor needed by the actual isolated-contact construction. -/
theorem distinctFromFarProbe {V E : Type} (p : V → V) (T : E → E) (F : V → E)
    (cov : ∀ x, F (p x) = T (F x)) (i : V) (r : E → Rat) (k : Nat)
    (hit : r (F i) ≠ 0) (far : r (F (walk p k i)) = 0) :
    F (p i) ≠ F i := by
  intro h
  have eq := propagate p T F cov i h k
  exact hit ((congrArg r eq).symm.trans far)

/-- In the branch that the second bracket hits a volume-star edge, and
in the branch that it hits a clover edge, the remoter endpoint lies within
five bonds. Disjoint balls of radius five have no shared canonical edge. -/
theorem remoteRadius (d₁ d₂ d₃ : Nat)
    (h : (d₁ ≤ 1 ∧ d₂ ≤ 2 ∧ d₃ ≤ 2) ∨ (d₁ ≤ 2 ∧ d₂ ≤ 2 ∧ d₃ ≤ 1)) :
    d₁ + d₂ + d₃ ≤ 5 := by omega

/-- The velocity variable is the normalized ratio of constraint coefficients,
not the speed of a new material species or an observable in continuum GR.
The equality also fixes the factor two in the near-lightlike asymptotic. -/
theorem speedGap (c d : Rat) (hc : c ≠ 0) :
    (1-d/c)*(1+d/c) = (c*c-d*d)/(c*c) := by grind

/-- A mesh-uniform positive initial margin plus a smaller uniform drift error
prevents the event. All-timelike on each finite graph does not supply that
margin for a family of graphs. -/
theorem margin (r₀ r m e : Rat) (hm : m ≤ r₀) (he : e < m)
    (drift : r₀-r ≤ e) : 0 < r := by grind

end LQG.Canonical.CubicDustBrownDomainAudit

import Std

/-! Disjoint leakage sectors and exact Bernoulli contact combinatorics
used to remove finite spin cutoffs from true-clock fluctuation readouts. -/
namespace LQG.Canonical.CubicDustContactFluctuation

/-- Doubled spin labels here are natural numbers. A local true root
applied to a globally capped input can leak only on its own edges. -/
def leakage {Edge : Type} (S : Edge→Prop) (J : Nat) (out : Edge→Nat) : Prop :=
  (∃e, S e ∧ J<out e) ∧ (∀e, ¬S e→out e≤J)

/-- Peter–Weyl orthogonality on different local cap leakages. This
continues to hold on entangled input vectors in the global cap. -/
theorem disjointLeakage {Edge : Type} (A B : Edge→Prop) (J : Nat) (out : Edge→Nat)
    (hab : ∀e, A e→¬B e) (ha : leakage A J out) : ¬leakage B J out := by
  intro hb
  obtain ⟨e,hea,hj⟩ := ha.1
  have hi := hb.2 e (hab e hea)
  omega

structure Counts where
  ways : Nat
  first : Nat
  square : Nat
deriving Repr
/-- Tensoring two independent |+> loops into one cell adds once
one contact and three times zero contacts; keeps the exact count
and both unnormalized occupation moments. -/
def append (s : Counts) : Counts :=
  ⟨4*s.ways,4*s.first+s.ways,4*s.square+2*s.first+s.ways⟩
def counts : Nat→Counts
  | 0 => ⟨1,0,0⟩
  | k+1 => append (counts k)
theorem exactContactMoments (k : Nat) :
    4*(counts k).first=k*(counts k).ways ∧
    16*(counts k).square=k*(k+3)*(counts k).ways := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨h1,h2⟩ := ih
    simp only [counts,append,Nat.succ_eq_add_one]
    constructor <;> grind
theorem exactContactVariance (k : Nat) :
    16*(counts k).square*(counts k).ways =
      (4*(counts k).first)^2 + 3*k*(counts k).ways^2 := by
  obtain ⟨h1,h2⟩ := exactContactMoments k
  rw [h2,h1]
  grind

/-- The full Gaussian quadratic form has an intrinsic mass term s
and a separate term from the contact-volume fluctuations. -/
def covForm (u r m v s : Rat) := (s/4+3*m*m/16)*u*u+
  2*(3*m*v/16)*u*r+(3*v*v/16)*r*r
theorem properTimeVolumeEcho (u r m v s : Rat) :
    covForm u r m v s = s*u*u/4+3*(m*u+v*r)^2/16 := by
  unfold covForm;grind
theorem echoIsolatesIntrinsic (u r m v s : Rat) (h : m*u+v*r=0) :
    covForm u r m v s=s*u*u/4 := by rw [properTimeVolumeEcho,h];grind

end LQG.Canonical.CubicDustContactFluctuation

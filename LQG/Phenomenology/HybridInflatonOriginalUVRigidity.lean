import Std

namespace LQG.Phenomenology.HybridInflatonOriginalUVRigidity

/-! Exact finite operator-order bookkeeping of the true tagged oscillator row.
The symbols a, d, C and g do not commute here. The variable u=1/ω is central,
g=iπG_N G_op, and the output is subsequently applied to the bare row F_r.
The analytic graph-domain, positivity, and UV summation arguments are in
the companion note rather than axioms of this module. -/

inductive Letter where
  | a | d | c | g
  deriving DecidableEq, BEq, Repr

open Letter

structure Term where
  power : Int
  word : List Letter
  weight : Int
  deriving Repr

abbrev Expr := List Term

def prod (p q : Expr) : Expr :=
  p.flatMap fun v => q.map fun w =>
    ⟨v.power+w.power, v.word++w.word, v.weight*w.weight⟩

def scale (k : Int) (p : Expr) : Expr :=
  p.map fun v => { v with weight := k*v.weight }

def coeff (p : Expr) (n : Int) (w : List Letter) : Int :=
  p.foldl (fun s v => s + if v.power=n ∧ v.word=w then v.weight else 0) 0

/-- Three times tanh(au²), through the term of degree six.
The next term has degree ten and cannot enter a degree ≤5 result,
even after the one inverse power of the tagged free energy. -/
def T3 : Expr := [⟨2,[a],3⟩, ⟨6,[a,a,a],-1⟩]
/-- Four times the original real pair coefficient. -/
def P4 : Expr := [⟨1,[a],4⟩, ⟨3,[c],-1⟩]
/-- Twice the original retained number coefficient. -/
def A2 : Expr := [⟨-1,[],2⟩, ⟨1,[a],4⟩, ⟨1,[d],-2⟩, ⟨3,[c],-1⟩]
/-- Pure imaginary pair coefficient in these book-keeping variables. -/
def G2 : Expr := [⟨2,[g],1⟩]

/-- Actual bracket P(1+T²)−A T+gu²(1−T²), multiplied by 36. -/
def tagged : Expr :=
    scale 9 P4 ++ prod P4 (prod T3 T3) ++ scale (-6) (prod A2 T3)
    ++ scale 36 G2 ++ scale (-4) (prod G2 (prod T3 T3))

def jets : Expr := [
  ⟨2,[g],36⟩,
  ⟨3,[a,a],-72⟩, ⟨3,[d,a],36⟩, ⟨3,[c],-9⟩,
  ⟨5,[a,a,a],48⟩, ⟨5,[c,a],18⟩ ]

/-- Evaluate every word/power occurring in either expression through degree 5.
All other words vanish on both sides by the finite support definition. -/
def agrees (hi : Int) (p q : Expr) : Bool :=
  (p++q).all (fun v => decide (v.power>hi ∨
                     coeff p v.power v.word = coeff q v.power v.word))

theorem original_ordered_tagged_jets : agrees 5 tagged jets = true := by
  decide +kernel

theorem first_odd_insertion (w : List Letter)
    (h : w=[a,a] ∨ w=[d,a] ∨ w=[c]) :
    coeff tagged 3 w = coeff jets 3 w := by
  rcases h with h | h | h <;> subst w <;> decide +kernel

/-- The sign in the exact fifth-order mixed term is positive and the order
is C a, not a C; it is this order that gives positivity after testing with aF. -/
theorem fifth_order_positive_ordered_word :
    coeff tagged 5 [c,a] = 18 ∧ coeff tagged 5 [a,c] = 0
    ∧ coeff tagged 5 [a,a,a] = 48 := by decide +kernel

/-- If an adjoint graph segment stayed in the tagged-vacuum class, its fifth
odd coefficient would vanish. These two nonnegative summands then vanish
separately (abstract real argument in the companion). -/
theorem positive_sum_zero (x y : Int) (hx:0≤x) (hy:0≤y)
    (h:8*x+3*y=0) : x=0 ∧ y=0 := by omega

/-- Three-dimensional shell summability threshold for the worst possible
pair-amplitude power. An infrared or macro-volume extrapolation is not used. -/
theorem power_seven_threshold (k : Int) (h:k=2 ∨ k=3 ∨ k=5) : 7-2*k≥ -3 := by
  omega

/-- Leading powers for conjugating the normalized vacuum/target pair traces.
The omitted tanh term cannot affect a fifth-order result. -/
theorem high_mode_remainder_budget : (-1:Int)+10>5 ∧ 2+2*2>5 := by decide +kernel

end LQG.Phenomenology.HybridInflatonOriginalUVRigidity

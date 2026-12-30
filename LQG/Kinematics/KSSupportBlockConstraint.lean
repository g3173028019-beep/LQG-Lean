import Std.Tactic

/-! Fixed-eta support-block repair algebra on the genuine AL
minimal-graph orthogonal sectors. Arbitrary finite block sums and
their commutators restrict exactly to each occupied sector. -/
namespace LQG.Kinematics.KS.SupportBlockConstraint
open Lean.Grind
variable {A : Type} [Ring A]

def block (P H : A) := P*H*P
def br (a b : A) := a*b-b*a

theorem same_block (P H : A) (hp:P*P=P) : block P H*P=block P H := by
  unfold block
  grind [Semiring.mul_assoc]

theorem other_block (P Q H : A) (hpq:P*Q=0) : block P H*Q=0 := by
  unfold block
  grind [Semiring.mul_assoc]

theorem block_range (P H : A) (hp:P*P=P) : P*block P H=block P H := by
  unfold block
  grind [Semiring.mul_assoc]

section
variable {I : Type} [DecidableEq I]
def sumBlocks (T : I → A) : List I → A
  | [] => 0
  | i::xs => T i+sumBlocks T xs
def repeatAdd (x : A) : Nat → A
  | 0 => 0
  | n+1 => x+repeatAdd x n
def multiplicity (j : I) : List I → Nat
  | [] => 0
  | i::xs => (if i=j then 1 else 0)+multiplicity j xs

/-- Direct finite block restriction at every list length; no
assumption of pairwise commuting generators on an occupied block. -/
theorem sum_restriction (T P : I → A) (j : I) (xs : List I)
    (h : ∀ i, T i*P j=if i=j then T j else 0) :
    sumBlocks T xs*P j=repeatAdd (T j) (multiplicity j xs) := by
  induction xs with
  | nil => simp [sumBlocks,repeatAdd,multiplicity] <;> grind
  | cons i xs ih =>
    simp only [sumBlocks,multiplicity]
    rw [Semiring.right_distrib,h i,ih]
    by_cases hij : i=j
    · simp only [hij,if_true]
      have hh : 1+multiplicity j xs=multiplicity j xs+1 := by omega
      rw [hh]
      rfl
    · simp [hij,repeatAdd] <;> grind

end

/-- If two full block sums restrict to X,Y on one sector, and
these preserve its range, the divided-bracket issue is entirely
the true occupied block's bracket, not a cross-block artifact. -/
theorem bracket_restriction (S T P X Y : A)
    (hs:S*P=X) (ht:T*P=Y) (hx:P*X=X) (hy:P*Y=Y) :
    br S T*P=br X Y := by
  have h1 : S*Y=X*Y := by
    calc
      S*Y=S*(P*Y) := by rw [hy]
      _=(S*P)*Y := by grind
      _=X*Y := by rw [hs]
  have h2 : T*X=Y*X := by
    calc
      T*X=T*(P*X) := by rw [hx]
      _=(T*P)*X := by grind
      _=Y*X := by rw [ht]
  unfold br
  simp only [Ring.sub_eq_add_neg, Semiring.right_distrib, Ring.neg_mul, Semiring.mul_assoc, hs, ht, h1, h2]

end LQG.Kinematics.KS.SupportBlockConstraint

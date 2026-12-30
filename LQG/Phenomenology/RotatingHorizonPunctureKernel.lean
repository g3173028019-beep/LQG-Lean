import Std

/-! # Normalization of the true backward puncture-removal kernel
The microscopic channel at fixed finite distance D from the affine
wall has D'=D+a,D+a−2,...,|D−a|. Factoring out exp(η(D+a)) leaves
an exact q-polynomial identity valid even at η=0. This proves the
colour marginal is independent of the wall position without assuming
two nearly cancelling probabilities normalize. -/
namespace LQG.Phenomenology.RotatingPunctureKernel
open Lean.Grind
variable {R : Type} [Field R]

def geom (t : R) : Nat→R
  | 0 => 0
  | n+1 => 1+t*geom t n

theorem next_power (t : R) (n : Nat) : geom t (n+1)=geom t n+t^n := by
  induction n with
  | zero => simp [geom]; grind
  | succ n ih =>
    change 1+t*geom t (n+1)=geom t (n+1)+t^(n+1)
    have prev:geom t (n+1)=1+t*geom t n := rfl
    rw [Semiring.pow_succ]; grind

theorem joined (t : R) (m n : Nat) :
    geom t (m+n)=geom t m+t^m*geom t n := by
  induction m with
  | zero => simp [geom]; grind
  | succ m ih =>
    rw [show (m+1)+n=(m+n)+1 by omega,geom,ih,geom,Semiring.pow_succ]
    grind

theorem strip_extremes (t : R) (D a : Nat) :
    geom t (D+2)*geom t (a+2)=geom t (D+a+3)+t*geom t (D+1)*geom t (a+1) := by
  have c:=joined t (a+1) (D+2)
  have e : (a+1)+(D+2)=D+a+3 := by omega
  rw [e] at c
  have hi:=next_power t (a+1)
  have hd:geom t (D+2)=1+t*geom t (D+1) := rfl
  grind

/-- Terms correspond to allowed actual coupled representation labels,
rather than a free magnetic sum over all states including those below
the wall. n is the number of true channels. -/
def admissibleWeights (t : R) (n top : Nat) : R :=
  match n with
  | 0 => 0
  | n+1 => geom t (top+1)+t*admissibleWeights t n (top-2)

theorem physical_channel_sum (t : R) (D a : Nat) :
    admissibleWeights t (min D a+1) (D+a)=geom t (D+1)*geom t (a+1) := by
  induction D generalizing a with
  | zero =>
    simp [admissibleWeights,geom]; grind
  | succ D ih =>
    cases a with
    | zero =>
      simp [admissibleWeights,geom]; grind
    | succ a =>
      have hmin : min (D+1) (a+1)=min D a+1 := by omega
      rw [hmin,admissibleWeights]
      have hi : ((D+1)+(a+1))-2=D+a := by omega
      have ht : (D+1)+(a+1)+1=D+a+3 := by omega
      rw [hi,ht,ih]
      have hs:=strip_extremes t D a; grind

end LQG.Phenomenology.RotatingPunctureKernel
#print axioms LQG.Phenomenology.RotatingPunctureKernel.physical_channel_sum

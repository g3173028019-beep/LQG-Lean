import Std.Tactic

/-! Selected original-QSD homogeneous clock at fixed small scalar
time: moving spectral-cutoff bootstrap and exact geometric sums.
The maximum-velocity commutator estimates are analytical. -/
namespace LQG.Kinematics.KS.QSDClockFixedTimeGuard
open Lean.Grind

section
variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

def budget (r : R) : Nat → R
  | 0 => 0
  | n+1 => 1+r*budget r n

/-- Arbitrarily deep nested smooth spectral cutoff bootstrap.
I are integrated nonnegative transition expectations, r is
the small inverse-distance parameter, e is the commutator
remainder. No fixed bootstrap depth is assumed. -/
theorem nested_budget (I : Nat → R) (r e J : R) (m : Nat) (hr:0≤r)
    (hend:I m≤J)
    (hstep:∀ k, k<m → I k≤r*I (k+1)+e) :
    I 0≤r^m*J+e*budget r m := by
  induction m generalizing I with
  | zero => simp [budget] <;> grind
  | succ m ih =>
    have ht : ∀ k, k<m → I (k+1)≤r*I (k+2)+e := by
      intro k hk
      exact hstep (k+1) (by omega)
    have hb:=ih (fun k=>I (k+1)) hend ht
    have hm:=OrderedRing.mul_nonneg hr
      (show 0≤r^m*J+e*budget r m-I 1 by grind)
    have h0:=hstep 0 (by omega)
    simp only [budget,Semiring.pow_succ]
    grind

/- The exact symmetric localization identity used for a smooth
clock cutoff derivative: insertion of u on both sides and a
double-commutator remainder, checked without commuting operators. -/
end
section
variable {A : Type} [Ring A]
def br (a b : A) := a*b-b*a

theorem symmetric_cutoff (u B : A) :
    (u*u)*B+B*(u*u)=(u*B*u)+(u*B*u)+br u (br u B) := by
  simp only [br,Semiring.left_distrib,Semiring.right_distrib,Semiring.mul_assoc]
  grind

/- Leading moving-cutoff dissipative comparison as a scalar
form inequality: v exceeds the genuine commutator speed c. -/
end
section
variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

theorem moving_cutoff_budget (der C Cnext v c r e : R)
    (hder:der≤ (c-v)*r*C+r*r*Cnext+e) :
    der+(v-c)*r*C≤r*r*Cnext+e := by grind only

end
end LQG.Kinematics.KS.QSDClockFixedTimeGuard

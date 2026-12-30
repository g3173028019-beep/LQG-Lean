import Std.Tactic

/-! Sharp logarithmic validity of the four-port invariant squeezing
limit: exact finite-Jacobi correction, staggered-wave cancellation,
and tail-support arithmetic used in the continuum estimate. -/
namespace LQG.Kinematics.KS.FourPortLogWindow
open Lean.Grind
variable {R : Type} [CommRing R]

/-- If L=(n+1)(2d+1-n)/(4d), then the actual squared Jacobi entry
is L²(1+1/(4J²−1)). This equation is cleared of all denominators. -/
theorem relative_square_defect (J w : R) :
    (2*J*w)^2-(4*J^2-1)*w^2=w^2 := by grind only

theorem exact_first_error (d n : R) :
    (n+1)*(2*d+1-n)-2*d*(n+1)=1-n^2 := by grind only

theorem first_difference (n : R) :
    (1-(n-1)^2)-(1-n^2)=2*n-1 := by grind only

/-- After factoring the true (-i)^n squeezing phase, adjacent coefficient
errors enter by difference. Absolute summation would miss a full
factor of the geometric mean occupation. -/
theorem staggered_error (left right u y : R) :
    left*y-right*u*y=(left-right)*y+(1-u)*right*y := by grind only

/-- Commutator with a genuine discrete cutoff: the potentially large
Jacobi entries only multiply one-step cutoff differences. -/
theorem spatial_cutoff (a b c cL cR p q : R) :
    c*(a*p+b*q)-(a*(cL*p)+b*(cR*q))
      =a*(c-cL)*p+b*(c-cR)*q := by grind only

def tailMass (u : R) (d : Nat) := u^(d+1)
def coveredMass (u : R) (d : Nat) := 1-tailMass u d
theorem finite_cap (u : R) (d : Nat) :
    coveredMass u d+tailMass u d=1 := by
  unfold coveredMass
  grind only

theorem extra_shell (u : R) (d : Nat) :
    coveredMass u (d+1)-coveredMass u d=(1-u)*tailMass u d := by
  simp only [coveredMass,tailMass,Semiring.pow_succ]
  grind only

end LQG.Kinematics.KS.FourPortLogWindow

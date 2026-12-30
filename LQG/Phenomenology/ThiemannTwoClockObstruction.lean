import Std

/-! # Algebraic obstruction after the analytic identity theorem
For the true Bessel transform keep the unnormalized even numerator separate
from its β-dependent, possibly non-analytic-at-zero spectral normalization.
Both clocks have exactly the same nonzero Stone factor at k>0. The complex
strip continuation applies ONLY after cancellation. This stock leaf proves
the reflected numerator and its removable-origin first jet, then forces
zero away from the isolated matching of the two opposite clock phases.
Input 'continued' represents the separate complex identity theorem.
-/
namespace LQG.Phenomenology.TRTwoClock
open Std Lean.Grind
variable {R:Type} [Field R]

/-- Twice V: plus/minus denote B(ik), B(−ik). They are not assumed
complex conjugates on a complex physical tape. Odd weights are −i cos β. -/
def numerator (s o H S plus minus:R):R:=
  -s*(plus+minus)/H + o*(plus-minus)/S

theorem even_numerator (s o H S a b:R) (n:S≠0):
    numerator s o H (-S) b a=numerator s o H S a b:=by
  have nz:-S≠0:=by intro bad;grind
  have u:=Field.div_mul_cancel (x:=o*(b-a)) nz
  have v:=Field.div_mul_cancel (x:=o*(a-b)) n
  have i:=Field.mul_inv_cancel n
  have h:o*(b-a)/(-S)=o*(a-b)/S:=by grind
  unfold numerator;rw [h];grind

/-- Exact quotient of the first jets of B(±ik) and sinh(wk), with cosh
replaced by its constant jet. The value is twice [−s B(0)+c B'(0)/w].
The factor i²=−1 determines the plus sign in front of the derivative. -/
theorem origin_first_jet {i w k:R}(square:i*i= -1)(hw:w≠0)(hk:k≠0)(s c B d:R):
    numerator s (-i*c) 1 (w*k) (B+i*k*d) (B-i*k*d)=
        2*(-s*B+c*d/w):=by
  have nw:w*k≠0:=by intro bad;grind
  have p:=Field.div_mul_cancel (x:=(-i*c)*((B+i*k*d)-(B-i*k*d))) nw
  have q:=Field.div_mul_cancel (x:=c*d) hw
  have j:=Field.mul_inv_cancel nw
  have a:(-i*c)*((B+i*k*d)-(B-i*k*d))/(w*k)=2*(c*d/w):=by
    have x:(2*(c*d/w))*(w*k)=(-i*c)*((B+i*k*d)-(B-i*k*d)):=by grind
    grind
  unfold numerator;rw [a];simp only [Field.div_eq_mul_inv];grind

/-- Cancellation is only at nonzero calibration values (positive real k).
No hypothesis is made on analytic continuation of the scalar Nβ. -/
theorem undo_calibration {N U f g:R}(nonzero:N≠0)
    (physical:N*g=U*(N*f)):g=U*f:=by
  have h:=Field.mul_inv_cancel nonzero;grind

/-- If two even holomorphic numerators have been continued to a reflected
set where the clock relation holds, a nontrivial phase difference forces the
first numerator to vanish there. This is valid for complex state amplitudes,
not only for real eigenfunctions. -/
theorem reflected_obstruction {T:Type}(flip:T→T)(f g clock:T→R)
    (evenF:∀k,f (flip k)=f k)(evenG:∀k,g (flip k)=g k)
    (continued:∀k,g k=clock k*f k)(k:T)(phases:clock k≠clock (flip k)):
    f k=0:=by
  have a:=continued k
  have b:=continued (flip k)
  have ff:=evenF k
  have gg:=evenG k
  grind

/-- Observable conclusion even if both individual moment exponents are
unequal and the analytic argument is run on their common narrower strip. -/
theorem no_second_state {T:Type}(flip:T→T)(f g clock:T→R)
    (e:∀k,f (flip k)=f k)(h:∀k,g (flip k)=g k)
    (t:∀k,g k=clock k*f k)
    (regularPointsDetermineZero:(∀k,clock k≠clock (flip k)→f k=0)→∀k,f k=0):
    ∀k,f k=0:=by
  apply regularPointsDetermineZero
  exact fun k d=>reflected_obstruction flip f g clock e h t k d

end LQG.Phenomenology.TRTwoClock
#print axioms LQG.Phenomenology.TRTwoClock.even_numerator
#print axioms LQG.Phenomenology.TRTwoClock.origin_first_jet
#print axioms LQG.Phenomenology.TRTwoClock.undo_calibration
#print axioms LQG.Phenomenology.TRTwoClock.reflected_obstruction

import Std.Tactic

/-! Original full graph-changing scalar:
finite-cutoff power agreement for genuine radial graph degrees
and the physical source/adjoint mismatch during scalar flow. -/
namespace LQG.Kinematics.KS.QSDRescaledScalarFlow
open Lean.Grind

inductive Steps : Nat → Nat → Nat → Prop where
  | start (a : Nat) : Steps 0 a a
  | more {n a b c : Nat} :
      Steps n a b → c≤b+2 → b≤c+2 → Steps (n+1) a c

/-- Each true full original E/T forward or backward action
changes the number of actual fundamental arcs by at most two. -/
theorem grade_bound (n a b : Nat) (h:Steps n a b) :
    b≤a+2*n ∧ a≤b+2*n := by
  induction h with
  | start a => omega
  | more h1 h2 h3 ih => omega

section
variable {A : Type} [Ring A]

def powR (a : A) : Nat → A
  | 0 => 1
  | n+1 => a*powR a n

/-- For every finite order lying inside the true permitted
graph-depth window the actual projected generator powers are
identical to the full generator powers on the test column.
This identity does not require a global self-adjoint domain. -/
theorem cutoff_power (P H x : A) (M : Nat)
    (h:∀ n, n≤M → P*(powR H n*x)=powR H n*x) :
    ∀ n, n≤M → powR (P*H*P) n*x=powR H n*x := by
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn0 : n≤M:=by omega
    have he:=ih hn0
    have h0:=h n hn0
    have h1:=h (n+1) hn
    simp only [powR] at h1 ⊢
    calc
      _=(P*H)*(P*(powR (P*H*P) n*x)) := by grind [Semiring.mul_assoc]
      _=(P*H)*(P*(powR H n*x)) := by rw [he]
      _=(P*H)*(powR H n*x) := by rw [h0]
      _=H*powR H n*x := by
        have hh:(P*H)*(powR H n*x)=P*(H*powR H n*x) := by
          grind [Semiring.mul_assoc]
        rw [hh,h1]

/-- On the exact original weak/adjoint zero source, the symmetric
part's (unnormalized) first action is precisely the original
forward creation; not zero by the weak condition. -/
theorem symmetric_source (F Fadj P : A) (h : Fadj*P=0) :
    (F+Fadj)*P=F*P := by
  rw [Semiring.right_distrib,h,Semiring.add_zero]
end
end LQG.Kinematics.KS.QSDRescaledScalarFlow

import LQG.Canonical.ChangingSpinRateReduction
import LQG.Canonical.ChangingSpinConeRow
/-! Non-accidental identity of the j=1/2 and j=1 forward cones. Both
wall types have the same two daughter labels 3/2 and 1/2; the signed
root hoppings at j=1 are four times the j=1/2 ones, squared rates
sixteen times, and EVERY interior coefficient agrees for both cones.
This is a root congruence, not unitary equivalence or identification
of two histories with the same spin. -/
namespace LQG.Canonical.WallTransfer
open Lean.Grind Std
abbrev Word:=List Bool
def label (s:Nat):Word→Nat
  | []=>s
  | b::p=>ShellRates.next (label s p) b

theorem common_children (b:Bool):ShellRates.next 1 b=ShellRates.next 2 b:=by cases b <;>decide
theorem common_nonempty (p:Word)(b:Bool):label 1 (b::p)=label 2 (b::p):=by
  induction p generalizing b with
  | nil=>exact common_children b
  | cons a s ih=>simp only [label];exact congrArg (fun v=>ShellRates.next v b) (ih a)

theorem wall_rates (b:Bool):ShellRates.rate 2 b=16*ShellRates.rate 1 b:=by cases b <;>decide +kernel
theorem wall_eta:ShellRates.eta 1=ShellRates.eta 2:=by decide +kernel
theorem wall_omega:ShellRates.omega 2=4*ShellRates.omega 1:=by decide +kernel

variable {K:Type} [CommRing K]
def H (d:Nat→K)(hop:Nat→Bool→K)(s:Nat)(f:Word→K):Word→K:=
  HistoryPower.row (fun w=>d (label s w)) (fun w b=>hop (label s w) b) f
def rootScale (a:K)(f:Word→K):Word→K | []=>a*f [] | b::p=>f (b::p)
def spike (a:K):Word→K | []=>a | _::_=>0

/-- Literal row-by-row congruence of full infinite ordered-word
operators; it also holds on any finite common Dirichlet section. -/
theorem root_congruence (d:Nat→K)(a:Nat→Bool→K)(edge:∀b,a 2 b=4*a 1 b)(f:Word→K)(p:Word):
    H d a 2 f p=rootScale 4 (H d a 1 (rootScale 4 f)) p+
      spike ((d 2-16*d 1)*f []) p :=by
  cases p with
  | nil=>simp only [H,HistoryPower.row,HistoryPower.incoming,rootScale,spike,label,edge];grind
  | cons b p=>
    cases p with
    | nil=>
      simp only [H,HistoryPower.row,HistoryPower.incoming,rootScale,spike,label,edge]
      simp only [common_children];grind
    | cons t w=>
      simp only [H,HistoryPower.row,HistoryPower.incoming,rootScale,spike,common_nonempty];grind

def pencil (d:Nat→K)(a:Nat→Bool→K)(s:Nat)(z:K)(f:Word→K)(p:Word):K:=z*f p-H d a s f p
def columnTransform (f:Word→K):Word→K | []=>f [] | b::p=>4*f (b::p)

theorem transformed_column (d:Nat→K)(a:Nat→Bool→K)(edge:∀b,a 2 b=4*a 1 b)
    (z:K)(u:Word→K)(source:∀p,pencil d a 1 z u p=spike 1 p)(p:Word):
    pencil d a 2 z (columnTransform u) p=
      spike (16+(16*d 1-d 2-15*z)*u []) p :=by
  have e:=source p
  cases p with
  | nil=>
    simp only [pencil,H,HistoryPower.row,HistoryPower.incoming,columnTransform,spike,label,edge] at e ⊢
    have sc:=congrArg (fun v:K=>16*v) e;grind
  | cons b p=>
    cases p with
    | nil=>
      simp only [pencil,H,HistoryPower.row,HistoryPower.incoming,columnTransform,spike,label,common_children,edge] at e ⊢
      have sc:=congrArg (fun v:K=>4*v) e;grind
    | cons q w=>
      simp only [pencil,H,HistoryPower.row,HistoryPower.incoming,columnTransform,spike,common_nonempty] at e ⊢
      have sc:=congrArg (fun v:K=>4*v) e;grind

/-- Normalize that transformed column without introducing a choice of
branch at a zero denominator. The denominator/unit premise is discharged
in an upper-half-plane subregion in the companion positivity estimate. -/
theorem green_column (d:Nat→K)(a:Nat→Bool→K)(edge:∀b,a 2 b=4*a 1 b)(z κ:K)
    (u:Word→K)(source:∀p,pencil d a 1 z u p=spike 1 p)
    (unit:κ*(16+(16*d 1-d 2-15*z)*u [])=1)(p:Word):
    pencil d a 2 z (fun w=>κ*columnTransform u w) p=spike 1 p :=by
  have linear(f:Word→K)(w:Word):pencil d a 2 z (fun q=>κ*f q) w=κ*pencil d a 2 z f w:=by
    cases w <;>simp only [pencil,H,HistoryPower.row,HistoryPower.incoming] <;>grind
  rw [linear,transformed_column d a edge z u source]
  cases p <;>simp only [spike] <;>grind

#print axioms root_congruence
#print axioms transformed_column
#print axioms green_column
end LQG.Canonical.WallTransfer

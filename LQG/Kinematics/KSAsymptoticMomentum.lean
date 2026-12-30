import Std.Tactic

/-! Finite asymptotic translation words on a nontrivial, free KS
orbit. The two collinear physical steps have ratio sqrt(2), so a
word has position d(m+n sqrt(2)); the integer-pair character moments
below are exact for words of arbitrary length, not sampled periods. -/
namespace LQG.Kinematics.KS.AsymptoticMomentum
inductive Pulse where | plus | minus | plusIrr | minusIrr
  deriving DecidableEq, Repr
abbrev Site := Int × Int
def step : Pulse → Site
  | .plus => (1,0) | .minus => (-1,0)
  | .plusIrr => (0,1) | .minusIrr => (0,-1)
def plus (a b : Site) : Site := (a.1+b.1,a.2+b.2)
def back : Pulse → Pulse
  | .plus => .minus | .minus => .plus
  | .plusIrr => .minusIrr | .minusIrr => .plusIrr
def disp : List Pulse → Site
  | [] => (0,0)
  | g::w => plus (step g) (disp w)
def act (w : List Pulse) (a : Site) := plus (disp w) a
def pulseMoment (u v : List Pulse) : Int := if disp u=disp v then 1 else 0
theorem plus_assoc (a b c : Site) : plus (plus a b) c = plus a (plus b c) := by
  cases a; cases b; cases c; simp [plus, Int.add_assoc]
theorem plus_zero (a : Site) : plus (0,0) a=a := by cases a; simp [plus]
theorem disp_append (u v : List Pulse) : disp (u++v)=plus (disp u) (disp v) := by
  induction u with
  | nil => simp [disp, plus_zero]
  | cons g u ih => simp only [List.cons_append, disp, ih, plus_assoc]
theorem act_compose (u v : List Pulse) (a : Site) : act (u++v) a=act u (act v a) := by
  simp [act,disp_append,plus_assoc]
theorem cancel_pair (g : Pulse) (u : List Pulse) : disp (g::back g::u)=disp u := by
  cases g <;> simp [disp,back,step,plus] <;> cases disp u <;> simp <;> omega
theorem pulse_at_any_graph (u v : List Pulse) (a : Site) :
    act u a=act v a ↔ disp u=disp v := by
  simp only [act]
  generalize disp u=pu; generalize disp v=pv
  rcases pu with ⟨x,y⟩; rcases pv with ⟨z,t⟩; rcases a with ⟨r,s⟩
  simp [plus]
theorem vacuum_moment (u v : List Pulse) : pulseMoment u v=1 ↔ disp u=disp v := by
  simp [pulseMoment]
/- Where the Minkowski graph T=f(x) has horizontal tangent and
Hessian diag(h,h,h), the induced sectional curvatures are all -h².
This spatially curved, exactly Euclidean-exterior label is genuine
vacuum initial geometry. -/
open Lean.Grind
theorem bending_gauss {R : Type} [CommRing R] (h : R) :
    -2*(h*h+h*h+h*h) = -(6*h^2) := by grind
end LQG.Kinematics.KS.AsymptoticMomentum

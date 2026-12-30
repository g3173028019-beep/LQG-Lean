import LQG.Kinematics.TorusKnotRationalAtlas
/-! Pole-free rational phase paths interpolate from 1 to any prescribed
circle rotation. Even the exceptional angle π is included via two
quarter turns. Their inverses are pole-free rational as well. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Rotation
open Lean.Grind RationalContacts ClosedCarrier ClosedCarrier.Laws
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
private theorem C (a:R):Rational (fun _:R=>a):=Rational.const a (by grind)
theorem compose_rat {f g:R→R} (A:Rational f) (B:Rational g):Rational (fun x=>f (g x)):=by
  obtain ⟨p,q,H⟩:=A
  have sub (s:List R):Rational (fun x=>val s (g x)):=by
    induction s with
    | nil=>exact C 0
    | cons a s ih=>exact (C a).add (B.mul ih)
  have n (t:R):val q (g t)≠0:=(H _).1
  have e:(fun x=>f (g x))=fun x=>val p (g x)*(val q (g x))⁻¹:=by
    funext x;have iv:=Field.mul_inv_cancel (n x);have p:=(H (g x)).2;grind
  rw [e];exact (sub p).mul ((sub q).inv n)
structure Rotor (R:Type u) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] where
  turn:R→Phase R
  zero:turn 0=1
  rat:rationalPhase turn
namespace Rotor
def reverse (w:Rotor R):Rotor R where
  turn x:=(w.turn x)⁻¹
  zero:=by rw [w.zero,inv_unit]
  rat:=⟨w.rat.1,w.rat.2.neg⟩
theorem atRat (w:Rotor R) {f:R→R} (q:Rational f):RZ (fun x=>(w.turn (f x)).val):=
  ⟨compose_rat w.rat.1 q,compose_rat w.rat.2 q⟩
end Rotor
theorem base_zero:base (0:R)=1:=by
  have iv:=Field.mul_inv_cancel (a:=(1:R)) (by grind)
  have u:((1:R)⁻¹)=1:=by grind
  apply Subtype.ext;change (⟨(1-0*0)*(1+0*0)⁻¹,2*0*(1+0*0)⁻¹⟩:Z R)=⟨1,0⟩
  rw [show (1:R)+0*0=1 by grind,u];apply Z.ext <;> dsimp <;> grind
theorem base_one: (base (1:R)).val=⟨0,1⟩:=by
  have q:=Field.mul_inv_cancel (a:=(2:R)) (by grind)
  apply Z.ext <;> dsimp [base,reChart,imChart] <;> rw [show (1:R)+1*1=2 by grind] <;> grind
def time (v:R):Rotor R where
  turn x:=base (v*x)
  zero:=by rw [show v*0=0 by grind,base_zero]
  rat:=by
    have A:rationalPhase (fun x:R=>base x):=entry_rational false
    have k: Rational (fun x:R=>v*x):=(C v).mul (Rational.var (by grind))
    exact ⟨compose_rat A.1 k,compose_rat A.2 k⟩
def twice:Rotor R where
  turn x:=base x*base x
  zero:=by rw [base_zero,unitL]
  rat:=by have P:RZ (fun x:R=>(base x).val):=entry_rational false;exact P.prod P
theorem reach (p:Phase R):∃w:Rotor R,w.turn 1=p:=by
  rcases chart_covers false p with special|⟨v,ev⟩
  · refine ⟨twice,?_⟩;rw [special];apply Subtype.ext
    change (base (1:R)).val.mul (base 1).val=⟨-1,0⟩
    rw [base_one];apply Z.ext <;> dsimp [Z.mul] <;> grind
  · refine ⟨time v,?_⟩;change base (v*1)=p;rw [show v*1=v by grind];exact ev
#print axioms compose_rat
#print axioms reach
end LQG.Kinematics.Trefoil.TorusKnot.Rotation

import LQG.Kinematics.TorusSharedVertexSymmetry
/-! The ambient graph moves are actual multivariate rational coordinate
expressions on ALL of R³, in BOTH directions, with every reciprocal
denominator nonzero everywhere. This is stronger than preservation of
rational test arcs and makes real-analytic regularity transparent. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Rotation
open Lean.Grind RationalContacts ClosedCarrier ClosedCarrier.Laws Intersection
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
inductive Rational3 (R:Type u) [Field R] :(Space R→R)→Prop
  | constant (k:R):Rational3 R (fun _=>k)
  | x:Rational3 R (fun p=>p.1)
  | y:Rational3 R (fun p=>p.2.1)
  | z:Rational3 R (fun p=>p.2.2)
  | add {f g:Space R→R}:Rational3 R f→Rational3 R g→Rational3 R (fun p=>f p+g p)
  | sub {f g:Space R→R}:Rational3 R f→Rational3 R g→Rational3 R (fun p=>f p-g p)
  | mul {f g:Space R→R}:Rational3 R f→Rational3 R g→Rational3 R (fun p=>f p*g p)
  | inv {f:Space R→R}:Rational3 R f→(∀p,f p≠0)→Rational3 R (fun p=>(f p)⁻¹)
abbrev Actual (F:Space R→Space R):Prop:=
  Rational3 R (fun p=>(F p).1) ∧ Rational3 R (fun p=>(F p).2.1) ∧ Rational3 R (fun p=>(F p).2.2)
private theorem substituted {f:R→R} {g:Space R→R} (A:Rational f) (B:Rational3 R g):
    Rational3 R (fun p=>f (g p)):=by
  obtain ⟨p,q,eq⟩:=A
  have poly (a:List R):Rational3 R (fun v=>val a (g v)):=by
    induction a with
    | nil=>exact .constant 0
    | cons x b ih=>exact (Rational3.constant x).add (B.mul ih)
  have nz (v:Space R):val q (g v)≠0:=(eq _).1
  have e:(fun v=>f (g v))=fun v=>val p (g v)*(val q (g v))⁻¹:=by
    funext v;have i:=Field.mul_inv_cancel (nz v);have c:=(eq (g v)).2;grind
  rw [e];exact (poly p).mul ((poly q).inv nz)
private abbrev V (z:Space R→Z R):Prop:=Rational3 R (fun p=>(z p).re) ∧ Rational3 R (fun p=>(z p).im)
private theorem prod {a b:Space R→Z R} (A:V a) (B:V b):V (fun x=>(a x).mul (b x)):=
  ⟨(A.1.mul B.1).sub (A.2.mul B.2),(A.1.mul B.2).add (A.2.mul B.1)⟩
theorem both_regular (l:R) (u v:Rotor R):Actual (move l u v):=by
  let X:=Rational3.x (R:=R);let Y:=Rational3.y (R:=R);let Z₀:=Rational3.z (R:=R)
  have n:Rational3 R spatialNorm:=((X.mul X).add (Y.mul Y)).add (Z₀.mul Z₀)
  have d:Rational3 R (fun p=>(den p)⁻¹):=((Rational3.constant 1).add n).inv (fun p=>by change den p≠0;have z:=positive_den p;grind)
  have z:V (fun p=>(unproject p).1):=⟨d.mul ((Rational3.constant 2).mul X),d.mul ((Rational3.constant 2).mul Y)⟩
  have w:V (fun p=>(unproject p).2):=⟨d.mul ((Rational3.constant 2).mul Z₀),d.mul (n.sub (.constant 1))⟩
  have rad:Rational3 R (fun p=>weight l (unproject p)):=
    ((((z.1.mul z.1).add (z.2.mul z.2)).mul (.constant l⁻¹)).mul (.constant l⁻¹))
  have p:V (fun x=>(twist l u v (unproject x)).1):=prod ⟨substituted u.rat.1 rad,substituted u.rat.2 rad⟩ z
  have q:V (fun x=>(twist l u v (unproject x)).2):=prod ⟨substituted v.rat.1 rad,substituted v.rat.2 rad⟩ w
  have D:Rational3 R (fun x=>(1-(twist l u v (unproject x)).2.im)⁻¹):=
    ((Rational3.constant 1).sub q.2).inv (fun x=>away_from_pole l u v _ (sphere x) (north_not_hit x))
  exact ⟨D.mul p.1,D.mul p.2,D.mul q.1⟩
theorem common_translation {l r:R} (h:Radii l r) (a b:Slope) (w:Roots (R:=R) a b):
    ∃F G:Space R→Space R,Actual F ∧ Actual G ∧ (∀p,G (F p)=p) ∧ (∀p,F (G p)=p) ∧
      (∀t,F (spacePoint a l r t)=spacePoint a l r (w.val*t)) ∧
      ∃v:Phase R,∀t,F (spacePoint b l r t)=spacePoint b l r (v*t):=by
  have inB:slopeEq b (winding a w.val):=(detects b _).mp ((character_of_slope a b w.val).trans w.property)
  obtain ⟨v,q⟩:=(exact_phase b _).mp inB
  obtain ⟨X,e⟩:=reach (winding a w.val).1;obtain ⟨Y,f⟩:=reach (winding a w.val).2
  have both:(X.turn 1,Y.turn 1)=winding a w.val:=Prod.ext e f
  exact ⟨move l X Y,move l X.reverse Y.reverse,both_regular l X Y,both_regular l X.reverse Y.reverse,
    inverse_move l X Y,forward_move l X Y,action_on_slope h a X Y _ both,v,action_on_slope h b X Y v (both.trans q.symm)⟩
#print axioms both_regular
#print axioms common_translation
end LQG.Kinematics.Trefoil.TorusKnot.Rotation

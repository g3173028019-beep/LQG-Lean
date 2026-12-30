import LQG.Kinematics.GlobalAmbientTorusTwist
import LQG.Kinematics.ProperTorusNetwork
/-! Each simultaneous angular translation preserving this *pair* of torus
knots extends across all of R³ as a rational bijection with rational
inverse. These restrictions act transitively on the actual common
vertices. Only the induced finite permutation group, not the ambient
map away from the support, is asserted to have finite order. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Rotation
open Lean.Grind RationalContacts ClosedCarrier ClosedCarrier.Laws Intersection
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
private theorem C (a:R):Rational (fun _:R=>a):=Rational.const a (by grind)
private theorem unproject_rat {g:R→Space R} (G:RS g):RZ (fun t=>(unproject (g t)).1) ∧ RZ (fun t=>(unproject (g t)).2):=by
  have n:Rational (fun t=>spatialNorm (g t)):=((G.1.mul G.1).add (G.2.1.mul G.2.1)).add (G.2.2.mul G.2.2)
  have d:Rational (fun t=>(den (g t))⁻¹):=((C 1).add n).inv (fun t=>by change den (g t)≠0;have w:=positive_den (g t);grind)
  have z:RZ (fun t=>znum (g t)):=⟨(C 2).mul G.1,(C 2).mul G.2.1⟩
  have w:RZ (fun t=>wnum (g t)):=⟨(C 2).mul G.2.2,n.sub (C 1)⟩
  exact ⟨RZ.scaled d z,RZ.scaled d w⟩
theorem valid_move (l:R) (u v:Rotor R):IsMove (move l u v):=by
  intro f F
  obtain ⟨a,b⟩:=unproject_rat F
  have t:Rational (fun x=>weight l (unproject (f x))):=(a.normed.mul (C l⁻¹)).mul (C l⁻¹)
  have P:RZ (fun x=>(twist l u v (unproject (f x))).1):=(u.atRat t).prod a
  have Q:RZ (fun x=>(twist l u v (unproject (f x))).2):=(v.atRat t).prod b
  have D:Rational (fun x=>(1-(twist l u v (unproject (f x))).2.im)⁻¹):=
    ((C 1).sub Q.2).inv (fun x=>away_from_pole l u v _ (sphere (f x)) (north_not_hit (f x)))
  exact ⟨D.mul P.1,D.mul P.2,D.mul Q.1⟩
theorem action_on_slope {l r:R} (h:Radii l r) (S:Slope) (u v:Rotor R) (t:Phase R)
    (turns:(u.turn 1,v.turn 1)=winding S t) (x:Phase R):
    move l u v (spacePoint S l r x)=spacePoint S l r (t*x):=by
  unfold spacePoint;rw [on_torus h]
  apply congrArg (fun w:Phase R×Phase R=>project (pairL l r w))
  apply Prod.ext
  · have e:=congrArg Prod.fst turns
    change u.turn 1=deckPower t S.first at e
    change u.turn 1*deckPower x S.first=deckPower (t*x) S.first;rw [e,power_product]
  · have e:=congrArg Prod.snd turns
    change v.turn 1=deckPower t S.second at e
    change v.turn 1*deckPower x S.second=deckPower (t*x) S.second;rw [e,power_product]
theorem extension {l r:R} (h:Radii l r) (a b:Slope) (w:Roots (R:=R) a b):
    ∃F G:Space R→Space R,IsMove F ∧ IsMove G ∧ (∀p,G (F p)=p) ∧ (∀p,F (G p)=p) ∧
      (∀t,F (spacePoint a l r t)=spacePoint a l r (w.val*t)) ∧
      ∃v:Phase R,∀t,F (spacePoint b l r t)=spacePoint b l r (v*t):=by
  have inB:slopeEq b (winding a w.val):=(detects b _).mp ((character_of_slope a b w.val).trans w.property)
  obtain ⟨v,q⟩:=(exact_phase b _).mp inB
  obtain ⟨X,e⟩:=reach (winding a w.val).1
  obtain ⟨Y,f⟩:=reach (winding a w.val).2
  have both:(X.turn 1,Y.turn 1)=winding a w.val:=Prod.ext e f
  exact ⟨move l X Y,move l X.reverse Y.reverse,valid_move l X Y,valid_move l X.reverse Y.reverse,inverse_move l X Y,forward_move l X Y,
    action_on_slope h a X Y w.val both,v,action_on_slope h b X Y v (both.trans q.symm)⟩
theorem root_ratio (a b:Slope) (u v:Roots (R:=R) a b):deckPower (v.val*u.val⁻¹) (det a b)=1:=by
  have ie:=congrArg (fun t:Phase R=>deckPower t (det a b)) (inverseL u.val)
  change deckPower (u.val⁻¹*u.val) (det a b)=deckPower (1:Phase R) (det a b) at ie
  rw [power_product,u.property,unitR] at ie
  rw [power_product,v.property,unitL,ie];exact (seam (R:=R) a b).property
theorem transitive_vertices {l r:R} (h:Radii l r) (a b:Slope) (u v:Roots (R:=R) a b):
    ∃F G:Space R→Space R,IsMove F ∧ IsMove G ∧ (∀p,G (F p)=p) ∧ (∀p,F (G p)=p) ∧
      (∀p,equation a l r (F p)=0 ↔ equation a l r p=0) ∧
      (∀p,equation b l r (F p)=0 ↔ equation b l r p=0) ∧ F (touch h a b u).val=(touch h a b v).val:=by
  let w:Roots (R:=R) a b:=⟨v.val*u.val⁻¹,root_ratio a b u v⟩
  obtain ⟨F,G,Fr,Gr,lft,rgt,M,x,N⟩:=extension h a b w
  have preserves (s:Slope) (v:Phase R) (turn:∀q,F (spacePoint s l r q)=spacePoint s l r (v*q))
      (p:Space R):equation s l r (F p)=0 ↔ equation s l r p=0:=by
    rw [zero_eq,zero_eq,true_image h,true_image h]
    constructor
    · rintro ⟨q,e⟩;refine ⟨v⁻¹*q,?_⟩
      have y:=turn (v⁻¹*q);rw [inv_right,e] at y
      exact (lft _).symm.trans ((congrArg G y).trans (lft _))
    · rintro ⟨q,rfl⟩;exact ⟨v*q,(turn q).symm⟩
  refine ⟨F,G,Fr,Gr,lft,rgt,preserves _ _ M,preserves _ _ N,?_⟩
  change F (spacePoint a l r u.val)=spacePoint a l r v.val
  rw [M];change spacePoint a l r ((v.val*u.val⁻¹)*u.val)=_
  rw [assoc,inverseL,unitR]
#print axioms valid_move
#print axioms extension
#print axioms transitive_vertices
end LQG.Kinematics.Trefoil.TorusKnot.Rotation

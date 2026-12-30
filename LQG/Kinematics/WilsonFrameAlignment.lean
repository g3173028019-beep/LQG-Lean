import LQG.Kinematics.WilsonFrameHalfTurns
/-! Conjugating by honest unit quaternions preserves the Gram and
orientation data. Conversely, two pairs with the same Gram matrix can
be aligned by one explicitly built spin rotation, including central
or parallel directions. The only analytic input is Euclidean
normalization; no rotation-existence axiom is invoked. -/
namespace LQG.Kinematics.PetalOrientation
universe u
variable {R:Type u} [Lean.Grind.CommRing R]
namespace Q
theorem move_product (k p q:Q R) (hk:k.norm=1):(k.move p).prod (k.move q)=k.move (p.prod q):=by
  have cancel (z:Q R):k.bar.prod (k.prod z)=z:=by rw [←prod_assoc,bar_mul _ hk,eyeL]
  simp only [move,prod_assoc,cancel]
theorem act_dot (k:Q R) (hk:k.norm=1) (p q:V R):(k.act p).dot (k.act q)=p.dot q:=by
  let a:Q R:=⟨0,p⟩
  let b:Q R:=⟨0,q⟩
  have e:=congrArg Q.s (move_product k a b hk)
  change (k.move a).s*(k.move b).s-(k.move a).v.dot (k.move b).v=(k.move (a.prod b)).s at e
  rw [move_scalar _ _ hk,move_scalar _ _ hk,move_vector,move_vector,move_scalar _ _ hk] at e
  change 0*0-(k.act p).dot (k.act q)=0*0-p.dot q at e
  grind
theorem pure_product (p q:V R) : ((⟨0,p⟩:Q R).prod ⟨0,q⟩).v=p.cross q:=by
  apply V.ext <;> dsimp [prod,V.plus,V.scale] <;> grind
theorem act_cross (k:Q R) (hk:k.norm=1) (p q:V R):(k.act p).cross (k.act q)=k.act (p.cross q):=by
  let a:Q R:=⟨0,p⟩;let b:Q R:=⟨0,q⟩
  have ap:k.move a=⟨0,k.act p⟩:=by
    apply ext;exact move_scalar _ _ hk;all_goals rw [move_vector]
  have bp:k.move b=⟨0,k.act q⟩:=by
    apply ext;exact move_scalar _ _ hk;all_goals rw [move_vector]
  have e:=congrArg Q.v (move_product k a b hk)
  rw [ap,bp,pure_product,move_vector] at e
  exact e.trans (congrArg (act k) (pure_product ..))
theorem act_vol (k:Q R) (hk:k.norm=1) (a b c:V R):
    V.vol (k.act a) (k.act b) (k.act c)=V.vol a b c:=by
  rw [V.vol,act_cross k hk,act_dot k hk];rfl
theorem act_zero (k:Q R):k.act V.zero=V.zero:=by
  apply V.ext <;> dsimp [act,prod,bar,V.dot,V.cross,V.plus,V.scale,V.neg,V.zero] <;> grind
end Q
variable [Euclidean R]
/-- Fix the first axis exactly and move the second to its prescribed
target. Both planes of reflection are found even for rank-deficient
input, and their product is lifted to a single unit quaternion. -/
theorem align_fixing (axis p q:V R) (len:p.dot p=q.dot q) (proj:p.dot axis=q.dot axis):
    ∃k:Q R,k.norm=1 ∧ k.act axis=axis ∧ k.act p=q:=by
  by_cases eq:p=q
  · exact ⟨Q.eye,Q.norm_eye,Q.identity_act _,(Q.identity_act _).trans eq⟩
  · let n:=p.minus q
    have hn:n≠V.zero:=fun h=>eq ((V.minus_zero_iff p q).mp h)
    obtain ⟨s,hs⟩:=Euclidean.normalize n hn
    obtain ⟨m,hm,hax,hp⟩:=V.perp_two Euclidean.nontrivial axis p
    obtain ⟨r,hr⟩:=Euclidean.normalize m hm
    have ha:n.dot axis=0:=by rw [V.dot_minus,proj];grind
    refine ⟨(Q.half n s).prod (Q.half m r),?_,?_,?_⟩
    · rw [Q.norm_prod,Q.unit_half _ _ hs,Q.unit_half _ _ hr];grind
    · rw [Q.act_prod,Q.action_half _ _ _ hr,V.turn_perp _ _ _ hax,
        Q.action_half _ _ _ hs,V.turn_neg,V.turn_perp _ _ _ ha,V.neg_neg]
    · rw [Q.act_prod,Q.action_half _ _ _ hr,V.turn_perp _ _ _ hp,
        Q.action_half _ _ _ hs,V.turn_neg,V.turn_difference p q s len hs,V.neg_neg]
theorem align_two (a b c d:V R) (ac:a.dot a=c.dot c) (bd:b.dot b=d.dot d) (mix:a.dot b=c.dot d):
    ∃k:Q R,k.norm=1 ∧ k.act a=c ∧ k.act b=d:=by
  obtain ⟨g,hg,_,ga⟩:=align_fixing V.zero a c ac (by rw [V.dot_comm a,V.dot_comm c,V.dot_zero,V.dot_zero])
  have side:(g.act b).dot c=d.dot c:=by
    rw [←ga,Q.act_dot _ hg,V.dot_comm b,mix,V.dot_comm c,ga]
  obtain ⟨h,hh,fix,put⟩:=align_fixing c (g.act b) d ((Q.act_dot _ hg ..).trans bd) side
  exact ⟨h.prod g,by rw [Q.norm_prod,hh,hg];grind,
    by rw [Q.act_prod,ga,fix],by rw [Q.act_prod,put]⟩
#print axioms Q.act_dot
#print axioms Q.act_vol
#print axioms align_two
end LQG.Kinematics.PetalOrientation

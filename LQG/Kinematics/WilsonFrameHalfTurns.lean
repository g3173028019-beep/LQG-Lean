import LQG.Kinematics.WilsonThreePetalTomography
/-! A constructive Euclidean spin lift for loop tomography. Required of
the real coefficient ring is just normalization of each nonzero
three-vector, not an assumed covering or an assumed orbit theorem. Two
half-turns realize a reflection in each of two planes. -/
namespace LQG.Kinematics.PetalOrientation
universe u
variable {R:Type u} [Lean.Grind.CommRing R]
namespace V
theorem ext {p q:V R} (h:p.x=q.x) (j:p.y=q.y) (k:p.z=q.z): p=q:=by cases p;cases q;grind
def minus (p q:V R):V R:=⟨p.x-q.x,p.y-q.y,p.z-q.z⟩
def ex:V R:=⟨1,0,0⟩
def ey:V R:=⟨0,1,0⟩
def ez:V R:=⟨0,0,1⟩
theorem minus_zero_iff (p q:V R):p.minus q=zero ↔ p=q:=by
  constructor
  · intro h;have x:=congrArg V.x h;have y:=congrArg V.y h;have z:=congrArg V.z h
    dsimp [minus,zero] at x y z;apply ext <;> grind
  · rintro rfl;apply ext <;> dsimp [minus,zero] <;> grind
theorem dot_minus (a b c:V R):(a.minus b).dot c=a.dot c-b.dot c:=by dsimp [minus,dot];grind
theorem dot_zero (a:V R):zero.dot a=0:=by dsimp [zero,dot];grind
theorem neg_neg (a:V R):a.neg.neg=a:=by apply ext <;> dsimp [neg] <;> grind
theorem cross_perpL (a b:V R):(a.cross b).dot a=0:=by dsimp [cross,dot];grind
theorem cross_perpR (a b:V R):(a.cross b).dot b=0:=by dsimp [cross,dot];grind
theorem alternate (a b c:V R):(a.cross b).dot c= -((a.cross c).dot b):=by dsimp [cross,dot];grind
theorem perp_one {p:V R} (h:p≠zero) : ∃n:V R,n≠zero ∧ n.dot p=0 := by
  by_cases e:p.cross ex=zero
  · have h':p.cross ey≠zero := by
      intro f
      have u:=congrArg V.y e;have v:=congrArg V.z e;have w:=congrArg V.z f
      dsimp [cross,ex,ey,zero] at u v w
      apply h;apply ext <;> dsimp [zero] <;> grind
    exact ⟨_,h',cross_perpL ..⟩
  · exact ⟨_,e,cross_perpL ..⟩
/-- There always is a nonzero normal to two specified vectors, even if
they are zero or collinear. No global continuously chosen normal. -/
theorem perp_two (hne:(1:R)≠0) (p q:V R):∃n:V R,n≠zero ∧ n.dot p=0 ∧ n.dot q=0 := by
  by_cases c:p.cross q=zero
  · by_cases h:p=zero
    · subst p;by_cases g:q=zero
      · subst q;refine ⟨ex,fun e=>hne (congrArg V.x e),?_,?_⟩ <;> rw [dot_comm,dot_zero]
      · obtain ⟨n,hn,hq⟩:=perp_one g;exact ⟨n,hn,(dot_comm _ _).trans (dot_zero _),hq⟩
    · have pick (b:V R) (hb:p.cross b≠zero): ∃n:V R,n≠zero ∧ n.dot p=0 ∧ n.dot q=0 := by
        refine ⟨p.cross b,hb,cross_perpL ..,?_⟩
        rw [alternate,c,dot_zero];grind
      by_cases e:p.cross ex=zero
      · apply pick ey;intro f
        have u:=congrArg V.y e;have v:=congrArg V.z e;have w:=congrArg V.z f
        dsimp [cross,ex,ey,zero] at u v w
        apply h;apply ext <;> dsimp [zero] <;> grind
      · exact pick ex e
  · exact ⟨p.cross q,c,cross_perpL ..,cross_perpR ..⟩
end V
/-- Real Euclidean input. Ordinary real square roots supply it. It
intentionally need not hold over the rational points: a unit conjugator
cannot in general be chosen with rational coordinates. -/
class Euclidean (R:Type u) [Lean.Grind.CommRing R]:Prop where
  nontrivial:(1:R)≠0
  normalize:∀n:V R,n≠V.zero→∃r:R,r*r*n.dot n=1
namespace V
def turn (n:V R) (r:R) (p:V R):V R:=(scale (2*r*r*n.dot p) n).minus p
theorem turn_neg (n:V R) (r:R) (p:V R):(turn n r p.neg)=(turn n r p).neg:=by
  apply ext <;> dsimp [turn,scale,minus,neg,dot] <;> grind
theorem turn_perp (n:V R) (r:R) (p:V R) (h:n.dot p=0): turn n r p=p.neg:=by
  unfold turn;rw [h];apply ext <;> dsimp [scale,minus,neg] <;> grind
theorem turn_difference (p q:V R) (r:R) (len:p.dot p=q.dot q)
    (norm:r*r*(p.minus q).dot (p.minus q)=1):
    turn (p.minus q) r p=q.neg:=by
  have b:2*(p.minus q).dot p=(p.minus q).dot (p.minus q):=by dsimp [dot,minus] at *;grind
  have h:2*r*r*(p.minus q).dot p=1:=by grind
  unfold turn;rw [h];apply ext <;> dsimp [scale,minus,neg] <;> grind
end V
namespace Q
def half (n:V R) (r:R):Q R:=⟨0,V.scale r n⟩
def act (k:Q R) (p:V R):V R:=((k.prod ⟨0,p⟩).prod k.bar).v
def move (k q:Q R):Q R:=(k.prod q).prod k.bar
theorem unit_half (n:V R) (r:R) (h:r*r*n.dot n=1):(half n r).norm=1:=by
  dsimp only [half,norm];rw [V.dot_scale,V.dot_scaleR];grind
theorem action_half (n p:V R) (r:R) (h:r*r*n.dot n=1):act (half n r) p=V.turn n r p:=by
  apply V.ext <;> dsimp [act,half,prod,bar,V.turn,V.scale,V.minus,V.neg,V.dot,V.plus,V.cross] at * <;> grind
theorem move_scalar (k q:Q R) (h:k.norm=1):(k.move q).s=q.s:=by
  dsimp [move,prod,bar,norm,V.scale,V.neg,V.dot,V.plus,V.cross] at *;grind
theorem move_vector (k q:Q R):(k.move q).v=k.act q.v:=by
  apply V.ext <;> dsimp [act,move,prod,bar,V.scale,V.neg,V.dot,V.plus,V.cross] <;> grind
theorem bar_prod (p q:Q R):(p.prod q).bar=q.bar.prod p.bar:=by
  apply ext <;> dsimp [bar,prod,V.scale,V.neg,V.dot,V.plus,V.cross] <;> grind
theorem move_prod (k h q:Q R): (k.prod h).move q=k.move (h.move q):=by
  simp only [move,bar_prod,prod_assoc]
theorem act_prod (k h:Q R) (v:V R):(k.prod h).act v=k.act (h.act v):=by
  change ((k.prod h).move ⟨0,v⟩).v=_
  rw [move_prod,move_vector k,move_vector h]
theorem norm_eye:(eye:Q R).norm=1:=by dsimp [eye,norm,V.zero,V.dot];grind
theorem identity_act (v:V R):act eye v=v:=by
  apply V.ext <;> dsimp [act,eye,prod,bar,V.zero,V.dot,V.cross,V.plus,V.neg,V.scale] <;> grind
end Q
#print axioms V.perp_two
#print axioms V.turn_difference
#print axioms Q.action_half
end LQG.Kinematics.PetalOrientation

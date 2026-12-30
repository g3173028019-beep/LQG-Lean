import LQG.Canonical.ChangingSpinProjectionGap
/-! Sharp-onset physics on the ORIGINAL graph forms. Without evaluating
the unknown irrational threshold, its lower spectral edge is exactly
zero, not merely ≥0. The energy opens linearly up to two explicit
constants. The proof does not assume differentiability or a ground vector. -/
namespace LQG.Canonical.SignedEdge
open Lean.Grind Std ConeHP ConePencil SpinForm
variable {R:Type}[Field R][LE R][LT R][LawfulOrderLT R][IsLinearOrder R][OrderedRing R]
def Floor {J:RatLift R}(Q:Roots J)(g e:R):Prop:=
  ∀n (f:V n→R),e*mass nextT n 0 f≤eng Q g n 0 f
/-- The real specialization exists by the closed upper-ray argument in
ProjectionReal. This predicate specifies that threshold without naming
an unverified numerical approximation. -/
def Onset {J:RatLift R}(Q:Roots J)(c:R):Prop:=2<c ∧ Floor Q c 0 ∧ ∀h,h<c→¬Floor Q h 0
private theorem reciprocal_pos(x:R)(h:0<x):0<x⁻¹:=by
  have e:=Field.mul_inv_cancel (Preorder.ne_of_gt h)
  apply Classical.byContradiction;intro no
  have n:=OrderedRing.mul_nonneg (Std.le_of_lt h) (show 0≤ -x⁻¹ by grind);grind
private theorem affine {J:RatLift R}(Q:Roots J)(g h a b:R)(ab:a+b=1)(n:Nat)(f:V n→R):
    eng Q (a*g+b*h) n 0 f=a*eng Q g n 0 f+b*eng Q h n 0 f:=by
  have e:=congrArg (fun s:R=>s*hopping nextT (signed Q) n 0 f) ab
  dsimp only [eng,energy];grind
theorem combine {J:RatLift R}(Q:Roots J)(g h e z a b:R)(ab:a+b=1)(ap:0≤a)(bp:0≤b)
    (lo:Floor Q g e)(hi:Floor Q h z):Floor Q (a*g+b*h) (a*e+b*z):=by
  intro n f;rw [affine Q g h a b ab]
  have l:=OrderedRing.mul_le_mul_of_nonneg_left (lo n f) ap
  have r:=OrderedRing.mul_le_mul_of_nonneg_left (hi n f) bp;grind
private theorem floorTwo {J:RatLift R}(Q:Roots J):Floor Q 2 (-1):=by
  intro n f;have r:=critical_lower Q 2 (Std.le_refl _) n 0 f;grind
theorem no_gap {J:RatLift R}(Q:Roots J)(c e:R)(sharp:Onset Q c)(ep:0<e):¬Floor Q c e:=by
  intro gap
  let a:=(1+e)⁻¹
  have pos:0<1+e:=by grind
  have ap:0<a:=reciprocal_pos _ pos
  have ab:a+e*a=1:=by
    have v:=Field.mul_inv_cancel (Preorder.ne_of_gt pos)
    change (1+e)*(1+e)⁻¹=1 at v;dsimp only [a];grind
  have p:=OrderedRing.mul_pos ep ap
  have posh:=combine Q c 2 e (-1) a (e*a) ab (Std.le_of_lt ap) (Std.le_of_lt p) gap (floorTwo Q)
  rw [show a*e+e*a*(-1)=0 by grind] at posh
  have scale:=congrArg (fun t:R=>t*c) ab
  have earlier:a*c+e*a*2<c:=by
    have w:=OrderedRing.mul_pos p (show 0<c-2 by have h:=sharp.1;grind);grind
  exact sharp.2.2 _ earlier posh
theorem critical_packets {J:RatLift R}(Q:Roots J)(c e:R)(sharp:Onset Q c)(ep:0<e):
    ∃(n:Nat)(f:V n→R),0<mass nextT n 0 f ∧ 0≤eng Q c n 0 f ∧ eng Q c n 0 f<e*mass nextT n 0 f:=by
  apply Classical.byContradiction;intro no
  apply no_gap Q c e sharp ep;intro n f
  apply Classical.byContradiction;intro fail
  have p:=sharp.2.1 n f
  have lt:eng Q c n 0 f<e*mass nextT n 0 f:=by grind
  have nn:0≤eng Q c n 0 f:=by grind
  have hp:0<mass nextT n 0 f:=by
    apply Classical.byContradiction;intro bad
    have pr:=OrderedRing.mul_nonneg (Std.le_of_lt ep) (show 0≤ -mass nextT n 0 f by grind);grind
  exact no ⟨n,f,hp,nn,lt⟩
private theorem dmin {J:RatLift R}(Q:Roots J)(t:Nat):onSite Q 0≤onSite Q t:=by
  have tp:0≤(t:Rat):=Rat.natCast_nonneg
  have sq:=Rat.mul_nonneg tp tp
  have s:cas 1≤cas (t+1):=by unfold cas;rw [Rat.natCast_add,Rat.natCast_ofNat];grind
  have r:=J_mono J _ _ s
  rw [←Q.square _ (cas_nneg _),←Q.square _ (cas_nneg _)] at r
  exact sqrt_order _ _ (Q.nonneg _ (cas_nneg _)) r
private theorem site_mass {J:RatLift R}(Q:Roots J)(n t:Nat)(f:V n→R):
    onSite Q 0*mass nextT n t f≤weighted nextT (onSite Q) n t f:=by
  induction n generalizing t with
  | zero=>
    have r:=OrderedRing.mul_le_mul_of_nonneg_right (dmin Q t) (OrderedRing.sq_nonneg (a:=f .root))
    dsimp only [mass,weighted];grind
  | succ n ih=>
    have u:=ih (nextT t true) (fun p=>f (.child true p));have d:=ih (nextT t false) (fun p=>f (.child false p))
    have r:=OrderedRing.mul_le_mul_of_nonneg_right (dmin Q t) (OrderedRing.sq_nonneg (a:=f .root))
    dsimp only [mass,weighted] at *;grind
theorem lift_floor {J:RatLift R}(Q:Roots J)(g a e:R)(ap:0≤a)(L:Floor Q g e):
    Floor Q (g+a) (e+a*onSite Q 0):=by
  intro n f
  have s:=OrderedRing.mul_le_mul_of_nonneg_left (site_mass Q n 0 f) ap
  have l:=L n f;dsimp only [eng,energy] at *;grind
theorem above_lower {J:RatLift R}(Q:Roots J)(c a:R)(sharp:Onset Q c)(ap:0≤a):
    Floor Q (c+a) (a*onSite Q 0):=by
  have r:=lift_floor Q c a 0 ap sharp.2.1;rw [show 0+a*onSite Q 0=a*onSite Q 0 by grind] at r;exact r
theorem above_upper {J:RatLift R}(Q:Roots J)(c k e:R)(sharp:Onset Q c)(kp:0≤k)
    (h:Floor Q (c+k*(c-2)) e):e≤k:=by
  apply Classical.byContradiction;intro no
  have ep:0<e-k:=by grind
  let a:=(1+k)⁻¹
  have pos:0<1+k:=by grind
  have ap:0<a:=reciprocal_pos _ pos
  have ab:a+a*k=1:=by have x:=Field.inv_mul_cancel (Preorder.ne_of_gt pos);dsimp only [a];grind
  have r:=combine Q (c+k*(c-2)) 2 e (-1) a (a*k) ab (Std.le_of_lt ap)
    (OrderedRing.mul_nonneg (Std.le_of_lt ap) kp) h (floorTwo Q)
  have ag:a*(c+k*(c-2))+a*k*2=c:=by have u:=congrArg (fun t:R=>t*c) ab;grind
  rw [ag] at r
  have positive:0<a*e+a*k*(-1):=by have w:=OrderedRing.mul_pos ap ep;grind
  exact no_gap Q _ _ sharp positive r
theorem below_lower {J:RatLift R}(Q:Roots J)(c k:R)(sharp:Onset Q c)(k0:0≤k)(k1:k≤1):
    Floor Q (c-k*(c-2)) (-k):=by
  have p:=combine Q c 2 0 (-1) (1-k) k (by grind) (by grind) k0 sharp.2.1 (floorTwo Q)
  rw [show (1-k)*c+k*2=c-k*(c-2) by grind,show (1-k)*0+k*(-1)= -k by grind] at p
  exact p
theorem below_upper {J:RatLift R}(Q:Roots J)(c a e:R)(sharp:Onset Q c)(ap:0≤a)
    (p:Floor Q (c-a) e):e≤ -(a*onSite Q 0):=by
  have h:=lift_floor Q (c-a) a e ap p
  rw [show c-a+a=c by grind] at h
  apply Classical.byContradiction;intro no
  exact no_gap Q _ _ sharp (by grind) h
#print axioms critical_packets
#print axioms above_lower
#print axioms above_upper
#print axioms below_lower
#print axioms below_upper
end LQG.Canonical.SignedEdge

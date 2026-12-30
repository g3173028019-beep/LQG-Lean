import LQG.Kinematics.KnotScreenFiniteContacts
import LQG.Kinematics.CompactKnotGraphContacts
/-! A single spatially defined scalar smearing selects precisely one real
transverse puncture. It vanishes at *all* other contacts on the target knot
and on the *whole* support of every other curve in a chosen finite family.
No artificial continuation of constant edge labels through shared points
is involved. The amplitude is rational on all rational paths. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Private
open Lean.Grind RationalContacts
universe u
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def Regular (f:Space R→R):Prop:=∀{g:R→Space R},RS g→Rational (fun s=>f (g s))
def dist2 (p q:Space R):R:=
  (q.1-p.1)*(q.1-p.1)+(q.2.1-p.2.1)*(q.2.1-p.2.1)+(q.2.2-p.2.2)*(q.2.2-p.2.2)
theorem dist_zero (p q:Space R):dist2 p q=0 ↔ p=q:=by
  have n (a:R):0≤a*a:=by have e:=OrderedRing.sq_nonneg (a:=a);grind
  have z (a:R) (x:a*a=0):a=0:=by
    by_cases e:a=0;exact e
    have k:=Field.mul_inv_cancel e;grind
  constructor
  · intro e
    have x:=n (q.1-p.1);have y:=n (q.2.1-p.2.1);have d:=n (q.2.2-p.2.2)
    unfold dist2 at e
    have a:=z (q.1-p.1) (by grind);have b:=z (q.2.1-p.2.1) (by grind);have c:=z (q.2.2-p.2.2) (by grind)
    exact Prod.ext (by grind) (Prod.ext (by grind) (by grind))
  · rintro rfl;dsimp [dist2];grind
theorem regular_dist (p:Space R):Regular (dist2 p):=by
  intro g G
  have x:=G.1.sub (Jet.C p.1);have y:=G.2.1.sub (Jet.C p.2.1);have z:=G.2.2.sub (Jet.C p.2.2)
  exact ((x.mul x).add (y.mul y)).add (z.mul z)
private def mask (z:Space R) :List (Space R→R)→Space R→R
  | [],_=>1
  | f::fs,p=>f p*(f z)⁻¹*mask z fs p
private theorem normalized (z:Space R) (F:List (Space R→R)) (h:∀f∈F,f z≠0):mask z F z=1:=by
  induction F with
  | nil=>rfl
  | cons f fs ih=>rw [mask,Field.mul_inv_cancel (h _ List.mem_cons_self),ih (fun v hv=>h v (List.mem_cons_of_mem _ hv))];grind
private theorem vanishes (z p:Space R) (F:List (Space R→R)) (h:∃f∈F,f p=0):mask z F p=0:=by
  induction F with
  | nil=>simp at h
  | cons f fs ih=>
    obtain ⟨v,m,e⟩:=h;rcases List.mem_cons.mp m with rfl|q
    · rw [mask,e];grind
    · rw [mask,ih ⟨v,q,e⟩];grind
private theorem shaped (z:Space R) (F:List (Space R→R)) (each:∀f∈F,Regular f):Regular (mask z F):=by
  induction F with
  | nil=>exact fun _=>Jet.C 1
  | cons f fs ih=>
    intro g G
    have A:=each f List.mem_cons_self G
    have B:=ih (fun v hv=>each v (List.mem_cons_of_mem _ hv)) G
    exact (A.mul (Jet.C (f z)⁻¹)).mul B
theorem private_puncture {l r:R} (h:Radii l r) (s:Slope) (t:Phase R) (others:List (CompactModel R))
    (privateHere:∀A∈others,A.cut (spacePoint s l r t)≠0):
    let z:=spacePoint s l r t; let b:=nzTurn s;let N:=screen b l r (coord b (winding s t))
    ∃w:Space R→R,Regular w ∧ w z=1 ∧
      (∀p,equation s l r p=0→N p=0→p≠z→w p=0) ∧
      (∀A∈others,∀p,A.cut p=0→w p=0) ∧
      Jet (fun x:R=>N (spacePoint s l r (t*base x))) 0 (rate (slopeOf s b)) ∧ rate (R:=R) (slopeOf s b)≠0:=by
  classical
  let z:=spacePoint s l r t;let b:=nzTurn s
  obtain ⟨hits,exactHits⟩:=finite_hits h s t b (chosen_nonzero s)
  let X:=(hits.filter (fun p=>decide (p≠z))).map dist2
  let O:=others.map (fun A=>A.cut)
  let F:=X++O
  have nonzero:∀f∈F,f z≠0:=by
    intro f hf;rcases List.mem_append.mp hf with a|a
    · obtain ⟨p,pok,rfl⟩:=List.mem_map.mp a
      have neq:p≠z:=(of_decide_eq_true (List.mem_filter.mp pok).2)
      exact fun e=>neq ((dist_zero p z).mp e)
    · obtain ⟨A,ma,rfl⟩:=List.mem_map.mp a;exact privateHere A ma
  have reg:∀f∈F,Regular f:=by
    intro f hf;rcases List.mem_append.mp hf with a|a
    · obtain ⟨p,_,rfl⟩:=List.mem_map.mp a;exact regular_dist p
    · obtain ⟨A,_,rfl⟩:=List.mem_map.mp a;exact fun G=>A.rational_cut G
  refine ⟨mask z F,shaped z F reg,normalized z F nonzero,?_,?_,?_,rate_nonzero (chosen_nonzero s)⟩
  · intro p own hit ne
    have q:p∈hits:=(exactHits p).mpr ⟨own,hit⟩
    exact vanishes z p F ⟨dist2 p,List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨p,List.mem_filter.mpr ⟨q,decide_eq_true ne⟩,rfl⟩)),(dist_zero p p).mpr rfl⟩
  · intro A ha p hp
    exact vanishes z p F ⟨A.cut,List.mem_append.mpr (.inr (List.mem_map.mpr ⟨A,ha,rfl⟩)),hp⟩
  · let b':=nzTurn s
    rw [funext (screen_trace h s b' t)];exact signed_jet _
#print axioms private_puncture
end LQG.Kinematics.Trefoil.TorusKnot.Private

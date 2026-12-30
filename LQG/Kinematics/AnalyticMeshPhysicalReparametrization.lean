import LQG.Kinematics.AnalyticMeshCoarseHaar
/-! Actual reparametrization along equal compact spatial supports, not
merely equality of point sets. Use closed images of the two complement
intervals to prove continuity of the inverse-time coordinate at the
endpoints as well as in the interior. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete smaller)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def relContinuous (v:R→R)(a b:R):Prop:=∀t,closedRange a b t→∀e:R,0<e→∃d:R,0<d ∧
 ∀u,closedRange a b u→near d t u→near e (v t) (v u)
def sameImage (f g:R→P)(a b c d:R):Prop:=
 (∀t,closedRange a b t→reaches f g c d t) ∧ (∀s,closedRange c d s→reaches g f a b s)
attribute [local instance] Classical.propDecidable
def timeOf (f g:R→P)(c d t:R):R:=if h:reaches f g c d t then Classical.choose h else c
theorem time_hit (f g:R→P)(c d t:R)(hit:reaches f g c d t):
 closedRange c d (timeOf f g c d t) ∧ f t=g (timeOf f g c d t):=by
 classical dsimp [timeOf];rw [dif_pos hit];exact Classical.choose_spec hit
theorem time_bound_left {c d b:R}(lo:0≤c)(hi:d≤1)(r:closedRange c d b):segment b:=by
 obtain ⟨p,q⟩:=r;constructor <;> grind
theorem move_unique (f g:R→P)(c d t s:R)(inj:embedding g)(lo:0≤c)(hi:d≤1)
 (on:closedRange c d s)(eq:f t=g s):timeOf f g c d t=s:=by
 obtain ⟨I,h⟩:=time_hit f g c d t ⟨s,on,eq⟩
 exact inj _ _ (time_bound_left lo hi I) (time_bound_left lo hi on) (h.symm.trans eq)
theorem inverse_time {f g:R→P}{a b c d:R}(same:sameImage f g a b c d)(lo:0≤a)(hi:b≤1)(inj:embedding f):
 ∀t,closedRange a b t→timeOf g f a b (timeOf f g c d t)=t:=by
 intro t ht;obtain ⟨_,e⟩:=time_hit f g c d t (same.1 t ht)
 exact move_unique g f a b _ t inj lo hi ht e.symm
theorem actual_continuity (complete:orderComplete R)(f g:R→P){a b c d:R}(same:sameImage f g a b c d)
 (sep:apart f g)(inj:embedding g)(c0:0≤c)(d1:d≤1):relContinuous (timeOf f g c d) a b:=by
 intro t ht e ep
 let s:=timeOf f g c d t
 have hit:closedRange c d s ∧ f t=g s:=time_hit f g c d t (same.1 _ ht)
 have ss:segment s:=time_bound_left c0 d1 hit.1
 have noL:¬reaches f g c (s-e) t:=by
   rintro ⟨q,hq,matchQ⟩;have bd:closedRange c d q:=⟨hq.1,by have u:=hq.2;have sh:=hit.1.2;grind⟩
   have id:=inj q s (time_bound_left c0 d1 bd) ss (matchQ.symm.trans hit.2);have u:=hq.2;grind
 have noU:¬reaches f g (s+e) d t:=by
   rintro ⟨q,hq,matchQ⟩;have bd:closedRange c d q:=⟨by have l:=hq.1;have sh:=hit.1.1;grind,hq.2⟩
   have id:=inj q s (time_bound_left c0 d1 bd) ss (matchQ.symm.trans hit.2);have l:=hq.1;grind
 obtain ⟨l,lp,left⟩:=misses_open complete f g sep c0 (show s-e≤1 by have sh:=ss.2;grind) noL
 obtain ⟨u,up,right⟩:=misses_open complete f g sep (show 0≤s+e by have sh:=ss.1;grind) d1 noU
 obtain ⟨r,rp,rl,ru⟩:=smaller l u lp up;refine ⟨r,rp,?_⟩;intro v hv n
 obtain ⟨bound,eq⟩:=time_hit f g c d v (same.1 v hv)
 have missL:=left v (by dsimp [near] at *;grind)
 have missU:=right v (by dsimp [near] at *;grind)
 change s-e<timeOf f g c d v ∧ timeOf f g c d v<s+e
 constructor
 · by_cases e:s-e<timeOf f g c d v
   · exact e
   · exact False.elim (missL ⟨_,⟨bound.1,by grind⟩,eq⟩)
 · by_cases e:timeOf f g c d v<s+e
   · exact e
   · exact False.elim (missU ⟨_,⟨by grind,bound.2⟩,eq⟩)
#print axioms actual_continuity
#print axioms inverse_time
end LQG.Kinematics.AnalyticMesh

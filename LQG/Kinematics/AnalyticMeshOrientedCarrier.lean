import LQG.Kinematics.AnalyticMeshFluxGraph
/-! Geometric atoms do not acquire an independent SU(2) degree for
a second parametrization. Their closed support is a physical key and
their endpoint orientation can be determined by one spatial convention. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def imageKey {f:R→P}{m:List P}(a:Atom f m):P→Prop:=fun p=>∃t,closedRange a.lo a.hi t ∧ f t=p
theorem same_key {f g:R→P}{m:List P}(a:Atom f m)(b:Atom g m)(h:sameCarrier a b):imageKey a=imageKey b:=by
 funext p;apply propext;constructor
 · rintro ⟨t,i,rfl⟩;obtain ⟨s,b,e⟩:=h.1 t i;exact ⟨s,b,e.symm⟩
 · rintro ⟨s,i,rfl⟩;obtain ⟨t,a,e⟩:=h.2 s i;exact ⟨t,a,e.symm⟩
theorem separated_ends {f:R→P}{m:List P}(a:Atom f m)(inj:embedding f):f a.lo≠f a.hi:=by
 intro e;have d:=a.direction;have mid:=inj _ _ (on_segment a ⟨by grind,by grind⟩) (on_segment a ⟨by grind,by grind⟩) e;grind
theorem end_location {f:R→P}{m:List P}(b:Atom f m){p:P}(occupied:p∈m)(onB:imageKey b p):
 f b.lo=p ∨ f b.hi=p:=by
 obtain ⟨s,i,e⟩:=onB;by_cases lo:s=b.lo
 · exact .inl (lo ▸ e)
 by_cases hi:s=b.hi
 · exact .inr (hi ▸ e)
 have inside:openRange b.lo b.hi s:=by obtain ⟨l,u⟩:=i;constructor <;> grind
 exact False.elim (b.free s inside (e.symm ▸ occupied))
theorem matched_orientation {f g:R→P}{m:List P}(a:Atom f m)(b:Atom g m)(inj:embedding f)(same:sameCarrier a b):
 (f a.lo=g b.lo ∧ f a.hi=g b.hi) ∨ (f a.lo=g b.hi ∧ f a.hi=g b.lo):=by
 have key:=same_key a b same
 have d:=a.direction;have n:=separated_ends a inj
 have l:imageKey b (f a.lo):=key ▸ (show imageKey a (f a.lo) from ⟨a.lo,⟨by grind,by grind⟩,rfl⟩)
 have u:imageKey b (f a.hi):=key ▸ (show imageKey a (f a.hi) from ⟨a.hi,⟨by grind,by grind⟩,rfl⟩)
 rcases end_location b a.left l with a0|a1 <;> rcases end_location b a.right u with b0|b1
 · exact False.elim (n (a0.symm.trans b0))
 · exact .inl ⟨a0.symm,b1.symm⟩
 · exact .inr ⟨a1.symm,b0.symm⟩
 · exact False.elim (n (a1.symm.trans b1))
def before (p q:V R):Prop:=p.x<q.x ∨ (p.x=q.x ∧ (p.y<q.y ∨ (p.y=q.y ∧ p.z<q.z)))
theorem swap_order {p q:V R}(ne:p≠q):before q p ↔ ¬before p q:=by
 unfold before;have n:¬(p.x=q.x ∧ p.y=q.y ∧ p.z=q.z):=fun h=>ne (V.ext h.1 h.2.1 h.2.2);grind
theorem midpoint_inside (a b:R)(lt:a<b):∃x:R,openRange a b x:=by
 obtain ⟨d,dp,da,_⟩:=LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane.smaller (b-a) (b-a) (by grind) (by grind)
 exact ⟨a+d,⟨by grind,by grind⟩⟩
theorem common_inside_property {f g:R→P}{m:List P}(a:Atom f m)(b:Atom g m)(same:sameCarrier a b)(Q:P→Prop):
 (∀t,openRange a.lo a.hi t→Q (f t)) ↔ (∀s,openRange b.lo b.hi s→Q (g s)):=by
 constructor
 · intro k s hs;obtain ⟨t,ht,e⟩:=same.2 s (closed_of_open hs)
   rw [e];exact k t (hit_interior b a hs ht e)
 · intro k t ht;obtain ⟨s,hs,e⟩:=same.1 t (closed_of_open ht)
   rw [e];exact k s (hit_interior a b ht hs e)
#print axioms matched_orientation
#print axioms common_inside_property
end LQG.Kinematics.AnalyticMesh

import LQG.Kinematics.KnotPrivateSmearing
import LQG.Kinematics.TrefoilAmbientInversion
/-! Every specified nondegenerate phase subarc of an arbitrary primitive
torus winding has a real private puncture after coupling in any finite
list of distinct compact rational carriers or any prescribed extra marked
points. This proves existence where the local flux insertion is needed,
rather than presupposing an isolatable point on each edge. -/
namespace LQG.Kinematics.Trefoil.TorusKnot.Private
open Lean.Grind RationalContacts ClosedCarrier
universe u v
variable {R:Type u} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
private theorem gap {P:Type v} (f:R→P) (inj:∀x y,f x=f y→x=y) (black:List P) (a b:R) (nz:a<b):
    ∃x:R,a<x ∧ x<b ∧ f x∉black:=by
  induction black generalizing a b with
  | nil=>
    have h:(2:R)*(2:R)⁻¹=1:=Field.mul_inv_cancel (by grind)
    have nn:0<(2:R)⁻¹:=Field.IsOrdered.inv_pos_iff.mpr (by grind)
    have strict:=OrderedRing.mul_pos (show 0<b-a by grind) nn
    exact ⟨(a+b)*(2:R)⁻¹,by grind,by grind,by simp⟩
  | cons p rest ih=>
    by_cases hit:∃x:R,a<x ∧ x<b ∧ f x=p
    · obtain ⟨s,lo,hi,hs⟩:=hit
      obtain ⟨t,at',ts,ok⟩:=ih a s lo
      refine ⟨t,at',by grind,fun v=>?_⟩
      rcases List.mem_cons.mp v with u|u
      · have e:=inj t s (u.trans hs.symm);grind
      · exact ok u
    · obtain ⟨t,at',tb,ok⟩:=ih a b nz
      exact ⟨t,at',tb,fun v=>by rcases List.mem_cons.mp v with same|m;exact hit ⟨t,at',tb,same⟩;exact ok m⟩
private theorem pool (A:CompactModel R) (others:List (CompactModel R)) (ne:∀B∈others,¬ContactGraph.Same A B):
    ∃xs:List (Space R),∀p,A.cut p=0→(p∈xs ↔ ∃B∈others,B.cut p=0):=by
  induction others with
  | nil=>exact ⟨[],by simp⟩
  | cons B Bs ih=>
    obtain ⟨ys,rest⟩:=ih (fun T ht=>ne T (List.mem_cons_of_mem _ ht))
    obtain ⟨zs,sites⟩:=ContactGraph.true_pair A B (ne B List.mem_cons_self)
    refine ⟨zs++ys,fun p own=>?_⟩
    rw [List.mem_append,sites,rest p own]
    constructor
    · rintro (⟨_,h⟩|⟨C,m,h⟩)
      · exact ⟨B,List.mem_cons_self,h⟩
      · exact ⟨C,List.mem_cons_of_mem _ m,h⟩
    · rintro ⟨C,m,h⟩;rcases List.mem_cons.mp m with rfl|q
      · exact .inl ⟨own,h⟩
      · exact .inr ⟨_,q,h⟩
theorem every_arc {l r:R} (h:Radii l r) (s:Slope) (b:Phase R) (U V:R) (active:U<V)
    (others:List (CompactModel R)) (away:∀B∈others,¬ContactGraph.Same (model s h) B)
    (oldMarks:List (Space R)):
    ∃x:R,U<x ∧ x<V ∧ let z:=spacePoint s l r (b*base x)
      z∉oldMarks ∧ ∀B∈others,B.cut z≠0:=by
  obtain ⟨xs,cover⟩:=pool (model s h) others away
  let f:=fun x:R=>spacePoint s l r (b*base x)
  have inj (x y:R) (e:f x=f y):x=y:=by
    have j:=actual_injective h s e
    have k:=congrArg (fun t=>b⁻¹*t) j
    simp only [inv_left] at k;exact base_inj k
  obtain ⟨x,lo,hi,fresh⟩:=gap f inj (xs++oldMarks) U V active
  have own:(model s h).cut (f x)=0:=(zero_eq ..).mpr ((true_image h s _).mpr ⟨_,rfl⟩)
  refine ⟨x,lo,hi,fun bad=>fresh (List.mem_append.mpr (.inr bad)),?_⟩
  intro B member touch
  exact fresh (List.mem_append.mpr (.inl ((cover _ own).mpr ⟨B,member,touch⟩)))
#print axioms every_arc
end LQG.Kinematics.Trefoil.TorusKnot.Private

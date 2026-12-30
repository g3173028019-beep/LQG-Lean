import LQG.Kinematics.AnalyticMeshGeometricWeyl
/-! Independent Haar samples can be attached to *physical keys*, not
blindly to occurrences in a word. Prove that an embedded path's genuine
subdivision never repeats such a key, and that physically interior-
disjoint coarse paths share no fine degree of freedom. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem ordered_tree {f:R→P}{m:List P}{l h:R}(T:Tree f m l h):l<h:=by
 induction T with
 | leaf a=>exact a.direction
 | join _ _ a b=>grind
theorem bounds_tree {f:R→P}{m:List P}{l h:R}(T:Tree f m l h):∀a∈leaves T,l≤a.lo ∧ a.hi≤h:=by
 induction T with
 | leaf b=>intro a h;have e:a=b:=by simpa [leaves] using h
           subst b;constructor <;> grind
 | join L H i j=>
   intro a ha;have l:=ordered_tree L;have h:=ordered_tree H
   rcases List.mem_append.mp ha with aL|aH
   · obtain ⟨lo,r⟩:=i a aL;exact ⟨lo,by grind⟩
   · obtain ⟨u,hi⟩:=j a aH;exact ⟨by grind,hi⟩
theorem different_keys {f:R→P}{m:List P}(inj:embedding f)(a b:Atom f m)(order:a.hi≤b.lo):imageKey a≠imageKey b:=by
 intro e
 obtain ⟨t,inside⟩:=midpoint_inside a.lo a.hi a.direction
 have on:imageKey a (f t):=⟨t,closed_of_open inside,rfl⟩
 obtain ⟨s,ons,eq⟩:=(e ▸ on: imageKey b (f t))
 have et:=inj s t (on_segment b ons) (on_segment a (closed_of_open inside)) eq
 obtain ⟨_,tu⟩:=inside;have sb:=ons.1;grind
theorem distinct_tree_keys {f:R→P}{m:List P}(inj:embedding f){l h:R}(T:Tree f m l h):
 ((leaves T).map imageKey).Nodup:=by
 induction T with
 | leaf a=>simp [leaves]
 | join L H left right=>
   rw [leaves,List.map_append,List.nodup_append]
   refine ⟨left,right,?_⟩;intro p pm q qm eq
   obtain ⟨a,ma,rfl⟩:=List.mem_map.mp pm;obtain ⟨b,mb,rfl⟩:=List.mem_map.mp qm
   have l:=(bounds_tree L _ ma).2;have u:=(bounds_tree H _ mb).1
   exact different_keys inj a b (by grind) eq
def coarseApart (f g:R→P):Prop:=∀t s,0<t→t<1→segment s→f t≠g s
theorem disjoint_curve_keys {f g:R→P}{m:List P}(sep:coarseApart f g)(a:Atom f m)(b:Atom g m):
 imageKey a≠imageKey b:=by
 intro e;obtain ⟨t,inside⟩:=midpoint_inside a.lo a.hi a.direction
 have on:imageKey a (f t):=⟨t,closed_of_open inside,rfl⟩
 obtain ⟨s,bound,h⟩:=(e ▸ on:imageKey b (f t))
 have al:=a.begin0;have ah:=a.end1;obtain ⟨i,j⟩:=inside
 exact sep t s (by grind) (by grind) (on_segment b bound) h.symm
#print axioms distinct_tree_keys
#print axioms disjoint_curve_keys
end LQG.Kinematics.AnalyticMesh

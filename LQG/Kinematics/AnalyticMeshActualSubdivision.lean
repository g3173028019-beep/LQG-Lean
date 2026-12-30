import LQG.Kinematics.AnalyticMeshCoincidentAtoms
/-! A finite physical mark set has finite preimage under every embedded
parametrization. Recursively insert these parameters into a subdivision
tree. This proves *existence* of a genuine finite partition, not only a
property conditional on receiving an already-adapted graph. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def embedding (f:R→P):Prop:=∀x y,segment x→segment y→f x=f y→x=y
theorem finite_preimage (f:R→P)(inj:embedding f)(marks:List P):
 ∃ts:List R,∀t,t∈ts ↔ segment t ∧ f t∈marks:=by
 induction marks with
 | nil=>exact ⟨[],by simp⟩
 | cons p ps ih=>
   obtain ⟨old,exactOld⟩:=ih
   by_cases found:∃s,segment s ∧ f s=p
   · obtain ⟨s,hs,eq⟩:=found;refine ⟨s::old,?_⟩;intro t;constructor
     · intro h;rcases List.mem_cons.mp h with rfl|m
       · exact ⟨hs,List.mem_cons.mpr (.inl eq)⟩
       · exact ⟨((exactOld t).1 m).1,List.mem_cons.mpr (.inr ((exactOld t).1 m).2)⟩
     · intro h;rcases List.mem_cons.mp h.2 with e|m
       · exact List.mem_cons.mpr (.inl (inj _ _ h.1 hs (e.trans eq.symm)))
       · exact List.mem_cons.mpr (.inr ((exactOld t).2 ⟨h.1,m⟩))
   · refine ⟨old,?_⟩;intro t;constructor
     · intro u;obtain ⟨a,b⟩:=(exactOld t).1 u;exact ⟨a,List.mem_cons.mpr (.inr b)⟩
     · intro h;rcases List.mem_cons.mp h.2 with e|m
       · exact False.elim (found ⟨t,h.1,e⟩)
       · exact (exactOld t).2 ⟨h.1,m⟩
inductive Tree (f:R→P)(m:List P) : R→R→Type where
 | leaf (piece:Atom f m):Tree f m piece.lo piece.hi
 | join {l u h:R}:Tree f m l u→Tree f m u h→Tree f m l h
def leaves {f:R→P}{m:List P}{l h:R}:Tree f m l h→List (Atom f m)
 | .leaf a=>[a]
 | .join x y=>leaves x++leaves y
theorem covers {f:R→P}{m:List P}{l h:R}(T:Tree f m l h):∀t,closedRange l h t→
 ∃a∈leaves T,closedRange a.lo a.hi t:=by
 induction T with
 | leaf a=>exact fun t ht=>⟨a,by simp [leaves],ht⟩
 | @join l u h left right a b=>
   intro t ht;by_cases inLeft:t≤u
   · obtain ⟨c,mem,hc⟩:=a t ⟨ht.1,inLeft⟩;exact ⟨c,List.mem_append.mpr (.inl mem),hc⟩
   · obtain ⟨c,mem,hc⟩:=b t ⟨by grind,ht.2⟩;exact ⟨c,List.mem_append.mpr (.inr mem),hc⟩
theorem cut_tree (f:R→P)(m:List P)(ts:List R)(valid:∀t∈ts,f t∈m){a b:R}(lo:0≤a)(hi:b≤1)(lt:a<b)
 (left:f a∈m)(right:f b∈m)(all:∀t,openRange a b t→f t∈m→t∈ts):Nonempty (Tree f m a b):=by
 induction ts generalizing a b with
 | nil=>exact ⟨.leaf ⟨a,b,lo,hi,lt,left,right,by intro t h mem;exact List.not_mem_nil (all t h mem)⟩⟩
 | cons z zs ih=>
   have v:∀t∈zs,f t∈m:=fun t h=>valid t (List.mem_cons.mpr (.inr h))
   have without (t:R)(h:openRange a b t)(p:f t∈m)(nz:t≠z):t∈zs:=((List.mem_cons.mp (all t h p)).resolve_left nz)
   by_cases inside:openRange a b z
   · obtain ⟨zl,zh⟩:=inside;have zm:=valid z List.mem_cons_self
     obtain ⟨L⟩:=ih v lo (show z≤1 by grind) zl left zm (by
        intro t h mem;obtain ⟨l,u⟩:=h;exact without t ⟨l,by grind⟩ mem (by grind))
     obtain ⟨H⟩:=ih v (show 0≤z by grind) hi zh zm right (by
        intro t h mem;obtain ⟨l,u⟩:=h;exact without t ⟨by grind,u⟩ mem (by grind))
     exact ⟨.join L H⟩
   · apply ih v lo hi lt left right;intro t h mem;exact without t h mem (fun e=>inside (e ▸ h))
theorem physical_tree (f:R→P)(m:List P)(inj:embedding f)(a:f 0∈m)(b:f 1∈m):Nonempty (Tree f m 0 1):=by
 obtain ⟨ts,spec⟩:=finite_preimage f inj m
 exact cut_tree f m ts (fun t h=>((spec t).1 h).2) (by grind) (by grind) (by grind) a b
   (fun t ht mem=>(spec t).2 ⟨closed_of_open ht,mem⟩)
#print axioms finite_preimage
#print axioms physical_tree
#print axioms covers
end LQG.Kinematics.AnalyticMesh

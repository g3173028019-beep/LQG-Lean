import LQG.Kinematics.AnalyticMeshFaceDualExposure
import LQG.Kinematics.AnalyticMeshPrivateCenterWilson
/-! Distinct-scale square perimeters on a common physical mesh. Their
edge banks need not be disjoint. A vertical unit segment can be chosen
which occurs exactly once on the first perimeter and never on the
second; it gives an honest central Haar sign flip of the mixed Wilson
moment. In the nm mesh, n- and m-mesh cells have widths m and n. -/
namespace LQG.Kinematics.AnalyticMesh.FaceElimination.CommonGrid
inductive Edge | h (x y:Nat) | v (x y:Nat) deriving DecidableEq,Repr
structure Box where
 x:Nat
 y:Nat
 w:Nat
 positive:0<w
def hor (x y w:Nat):List Edge:=(List.range w).map (fun k=>Edge.h (x+k) y)
def ver (x y w:Nat):List Edge:=(List.range w).map (fun k=>Edge.v x (y+k))
def flag (b:Bool)(xs:List Edge):SignedWord Edge:=xs.map (fun e=>(e,b))
def word (s:Box):SignedWord Edge:=flag true (hor s.x s.y s.w)++flag true (ver (s.x+s.w) s.y s.w)++
 flag false (hor s.x (s.y+s.w) s.w).reverse++flag false (ver s.x s.y s.w).reverse
theorem names (s:Box):(word s).map Prod.fst=hor s.x s.y s.w++ver (s.x+s.w) s.y s.w++
 (hor s.x (s.y+s.w) s.w).reverse++(ver s.x s.y s.w).reverse:=by simp [word,flag,List.map_map,Function.comp_def]
theorem hlabel (x y w:Nat){e:Edge}(h:e∈hor x y w):∃k,e=Edge.h k y:=by
 obtain ⟨k,_,eq⟩:=List.mem_map.mp h;exact ⟨x+k,eq.symm⟩
theorem vlabel (x y w:Nat){e:Edge}(h:e∈ver x y w):∃k,e=Edge.v x k:=by
 obtain ⟨k,_,eq⟩:=List.mem_map.mp h;exact ⟨y+k,eq.symm⟩
theorem hn (x y w:Nat):(hor x y w).Nodup:=by
 unfold hor;apply List.pairwise_map.mpr
 exact (List.nodup_range (n:=w)).imp (fun {a b} ne eq=>by have v:=Edge.h.inj eq;apply ne;omega)
theorem vn (x y w:Nat):(ver x y w).Nodup:=by
 unfold ver;apply List.pairwise_map.mpr
 exact (List.nodup_range (n:=w)).imp (fun {a b} ne eq=>by have v:=Edge.v.inj eq;apply ne;omega)
theorem uniqueness (s:Box):((word s).map Prod.fst).Nodup:=by
 rw [names]
 have v (e:Edge)(a b c d n m:Nat)(h:e∈hor a b n)(w:e∈ver c d m):False:=by
   obtain ⟨i,rfl⟩:=hlabel _ _ _ h;obtain ⟨j,id⟩:=vlabel _ _ _ w;cases id
 have hv (e:Edge)(a c d n m:Nat)(d':Nat)(ne:d≠d')(h:e∈hor a d n)(w:e∈hor c d' m):False:=by
   obtain ⟨i,rfl⟩:=hlabel _ _ _ h;obtain ⟨j,id⟩:=hlabel _ _ _ w;exact ne (Edge.h.inj id).2
 have vv (e:Edge)(a c d n m:Nat)(a':Nat)(ne:a≠a')(h:e∈ver a d n)(w:e∈ver a' c m):False:=by
   obtain ⟨i,rfl⟩:=vlabel _ _ _ h;obtain ⟨j,id⟩:=vlabel _ _ _ w;exact ne (Edge.v.inj id).1
 have positive:=s.positive
 change List.Pairwise (fun i j:Edge=>i≠j) _
 simp only [List.pairwise_append,List.mem_append,List.mem_reverse] 
 refine ⟨⟨⟨hn ..,vn ..,?_⟩,?_,?_⟩,?_,?_⟩
 · intro i h j k eq;subst j;exact v _ _ _ _ _ _ _ h k
 · apply List.pairwise_reverse.mpr;exact (hn ..).imp (fun h=>Ne.symm h)
 · intro i h j k eq;subst j;rcases h with a|b
   · exact hv _ _ _ _ _ _ _ (by omega) a k
   · exact v _ _ _ _ _ _ _ k b
 · apply List.pairwise_reverse.mpr;exact (vn ..).imp (fun h=>Ne.symm h)
 · intro i h j k eq;subst j;rcases h with (a|b)|c
   · exact v _ _ _ _ _ _ _ a k
   · exact vv _ _ _ _ _ _ _ (by omega) b k
   · exact v _ _ _ _ _ _ _ c k
theorem firstV (a b w:Nat)(non:0<w):Edge.v a b∈ver a b w:=List.mem_map.mpr ⟨0,List.mem_range.mpr non,by simp⟩
theorem privateColumn (s t:Box)(diff:s.w≠t.w):
 ∃c:Nat,(c=s.x ∨ c=s.x+s.w) ∧ c≠t.x ∧ c≠t.x+t.w:=by
 have h:=s.positive;have k:=t.positive
 by_cases a:s.x=t.x ∨ s.x=t.x+t.w
 · exact ⟨s.x+s.w,.inr rfl,by omega,by omega⟩
 · exact ⟨s.x,.inl rfl,by omega,by omega⟩
theorem exposedPair (s t:Box)(diff:s.w≠t.w):
 ∃c:Cut Edge Unit,c.boundary=word s ∧ c.clean ∧ lacks c.pivot (word t):=by
 obtain ⟨col,side,lo,hi⟩:=privateColumn s t diff
 let e:=Edge.v col s.y
 have inside:e∈(word s).map Prod.fst:=by
   rw [names];simp only [List.mem_append,List.mem_reverse];rcases side with eq|eq
   · exact .inr (eq ▸ firstV s.x s.y s.w s.positive)
   · exact .inl (.inl (.inr (eq ▸ firstV _ _ _ s.positive)))
 have out:lacks e (word t):=by
   intro mem;rw [names] at mem;simp only [List.mem_append,List.mem_reverse] at mem
   rcases mem with ((a|b)|c)|d
   · obtain ⟨_,id⟩:=hlabel _ _ _ a;dsimp [e] at id;cases id
   · obtain ⟨_,id⟩:=vlabel _ _ _ b;exact hi (Edge.v.inj id).1
   · obtain ⟨_,id⟩:=hlabel _ _ _ c;dsimp [e] at id;cases id
   · obtain ⟨_,id⟩:=vlabel _ _ _ d;exact lo (Edge.v.inj id).1
 obtain ⟨c,_,p,b,safe⟩:=split_face (word s) () e (uniqueness s) inside
 exact ⟨c,b,safe,p ▸ out⟩
#print axioms exposedPair
end LQG.Kinematics.AnalyticMesh.FaceElimination.CommonGrid

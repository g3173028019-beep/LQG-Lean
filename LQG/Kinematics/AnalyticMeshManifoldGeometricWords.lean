import LQG.Kinematics.AnalyticMeshManifoldCovariance
/-! On physical subarc words, equal parameter starts determine a genuine
orientation-preserving interval change. Reversed ends are handled by actual
time reversal, not by postulating an endpoint parity on a symbolic word. -/
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
theorem converse_key {f g:R→P}{m:List P}(a:Atom f m)(b:Atom g m)(eq:imageKey a=imageKey b):sameCarrier a b:=by
 constructor
 · intro t hx;have h:imageKey b (f t):=eq ▸ (show imageKey a (f t) from ⟨t,hx,rfl⟩);obtain ⟨s,hs,e⟩:=h;exact ⟨s,hs,e.symm⟩
 · intro s hx;have h:imageKey a (g s):=eq.symm ▸ (show imageKey b (g s) from ⟨s,hx,rfl⟩);obtain ⟨t,ht,e⟩:=h;exact ⟨t,ht,e.symm⟩
theorem reversed_embedding {f:R→P}(inj:embedding f):embedding (flip f):=by
 intro x y ix iy eq;have E:=inj (1-x) (1-y) (by obtain ⟨l,u⟩:=ix;constructor <;> grind) (by obtain ⟨l,u⟩:=iy;constructor <;> grind) eq;grind
theorem reversed_separation {f g:R→P}(sep:apart f g):apart f (flip g):=by
 intro t s ne;obtain ⟨r,rp,k⟩:=sep t (1-s) ne
 refine ⟨r,rp,?_⟩;intro u v n m;apply k u (1-v) n;dsimp [near] at *;constructor <;> grind
theorem rising_from_start (complete:orderComplete R){f g:R→P}{m:List P}(a:Atom f m)(b:Atom g m)
 (same:sameCarrier a b)(sep:apart f g)(fi:embedding f)(gi:embedding g)(start:f a.lo=g b.lo):
 ∃k:Rising f g a.lo a.hi b.lo b.hi,k.v a.lo=b.lo ∧ k.v a.hi=b.hi:=by
 let v:=timeOf f g b.lo b.hi
 have ne:=separated_ends b gi
 have stop:f a.hi=g b.hi:=by rcases matched_orientation a b fi same with s|n;exact s.2;exact False.elim (ne (start.symm.trans n.1))
 have rises:increasing v a.lo a.hi:=by rcases actual_order complete a b same sep fi gi with up|away;exact up.2;exact False.elim (ne (start.symm.trans away.1))
 have p (x:R)(h:closedRange a.lo a.hi x):closedRange b.lo b.hi (v x) ∧ f x=g (v x):=time_hit f g b.lo b.hi x (same.1 x h)
 have q (s:R)(h:closedRange b.lo b.hi s):∃x,closedRange a.lo a.hi x ∧ v x=s:=by
   obtain ⟨x,hx,eq⟩:=same.2 s h;exact ⟨x,hx,move_unique f g b.lo b.hi x s gi b.begin0 b.end1 h eq.symm⟩
 let k:Rising f g a.lo a.hi b.lo b.hi:=⟨v,rises,b.begin0,b.end1,p,q⟩
 have bdir:=b.direction
 exact ⟨k,move_unique f g b.lo b.hi _ _ gi b.begin0 b.end1 ⟨by grind,by grind⟩ start,
   move_unique f g b.lo b.hi _ _ gi b.begin0 b.end1 ⟨by grind,by grind⟩ stop⟩
structure Symbol (P:Type) where
 support:P→Prop
 entry:P
 out:P
def stamp {f:R→P}{m:List P}(e:Atom f m):Symbol P:=⟨imageKey e,f e.lo,f e.hi⟩
def word {f:R→P}{m:List P}{l h:R}(T:Tree f m l h):List (Symbol P):=(leaves T).map stamp
theorem stamp_inside {f g:R→P}{m:List P}{a b c d:R}(k:Rising f g a b c d)(e:Atom f m)(bounds:Subarc e a b):
 stamp (k.subAtom e bounds)=stamp e:=by
 have key:=same_key e (k.subAtom e bounds) (k.subImage e bounds)
 have l:=(k.matchPoint _ bounds.finishes.1).2;have h:=(k.matchPoint _ bounds.finishes.2).2
 change Symbol.mk (imageKey (k.subAtom e bounds)) (g (k.v e.lo)) (g (k.v e.hi))=Symbol.mk (imageKey e) (f e.lo) (f e.hi)
 rw [←key,←l,←h]
theorem rising_word {f g:R→P}{m:List P}{a b c d l h:R}(k:Rising f g a b c d)(T:Tree f m l h)
 (lo:a≤l)(hi:h≤b):∃U:Tree g m (k.v l) (k.v h),word U=word T:=by
 induction T with
 | leaf e=>exact ⟨.leaf (k.subAtom e ⟨lo,hi⟩),by simp only [word,leaves,List.map_cons,List.map_nil,stamp_inside]⟩
 | join L H il ih=>
   have l:=ordered_tree L;have h:=ordered_tree H;obtain ⟨X,xe⟩:=il lo (by grind);obtain ⟨Y,ye⟩:=ih (by grind) hi
   exact ⟨.join X Y,by change (leaves X++leaves Y).map stamp=(leaves L++leaves H).map stamp;rw [List.map_append,List.map_append];change word X++word Y=word L++word H;rw [xe,ye]⟩
theorem arbitrary_rising_word {f g:R→P}{m:List P}{a b c d l h j i:R}(k:Rising f g a b c d)(T:Tree f m l h)(U:Tree g m j i)
 (lo:a≤l)(hi:h≤b)(p:k.v l=j)(q:k.v h=i):word U=word T:=by
 subst j;subst i;obtain ⟨Z,eq⟩:=rising_word k T lo hi
 exact (congrArg (List.map stamp) (unique_leaves U Z)).trans eq
#print axioms rising_from_start
#print axioms arbitrary_rising_word
end LQG.Kinematics.AnalyticMesh.AtlasGeom

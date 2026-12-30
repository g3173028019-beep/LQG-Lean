import LQG.Kinematics.AnalyticMeshManifoldGeometricWords
/-! Complete coordinate-free word comparison. Equal unparametrized
subarcs have the same full finer word or the exactly reversed word
with every oriented edge inverted. Outer endpoint data decide which. -/
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind ClosedCarrier ClosedCarrier.Laws
open LQG.Kinematics.PetalOrientation (Spin)
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def Symbol.rev (z:Symbol P):Symbol P:=⟨z.support,z.out,z.entry⟩
def oppositeWord (xs:List (Symbol P)):List (Symbol P):=(xs.map Symbol.rev).reverse
theorem opposite_append (x y:List (Symbol P)):oppositeWord (x++y)=oppositeWord y++oppositeWord x:=by simp [oppositeWord]
theorem opposite_twice (x:List (Symbol P)):oppositeWord (oppositeWord x)=x:=by
 have e:(fun p:Symbol P=>p.rev.rev)=id:=funext (fun p=>rfl)
 simp only [oppositeWord,List.map_reverse,List.reverse_reverse,List.map_map,Function.comp_def,e,List.map_id]
theorem reversed_stamp {f:R→P}{m:List P}(e:Atom f m):stamp (flipAtom e)=(stamp e).rev:=by
 have key:=same_key e _ (flip_equiv e)
 change Symbol.mk (imageKey (flipAtom e)) (f (1-(1-e.hi))) (f (1-(1-e.lo)))=Symbol.mk (imageKey e) (f e.hi) (f e.lo)
 rw [←key,show 1-(1-e.hi)=e.hi by grind,show 1-(1-e.lo)=e.lo by grind]
theorem mirror_symbols {f:R→P}{m:List P}{l h:R}(T:Tree f m l h):word (mirrorTree T)=oppositeWord (word T):=by
 induction T with
 | leaf e=>simp only [mirrorTree,word,leaves,List.map_cons,List.map_nil,reversed_stamp,oppositeWord,List.reverse_cons,List.reverse_nil,List.nil_append]
 | join l h il ih=>
   have joinWords {g:R→P}{m:List P}{x y z:R}(a:Tree g m x y)(b:Tree g m y z):word (.join a b)=word a++word b:=List.map_append
   simp only [mirrorTree,joinWords,il,ih,opposite_append]
theorem oriented_words (complete:orderComplete R){f g:R→P}{m M:List P}(a:Atom f m)(b:Atom g m)
 (same:sameCarrier a b)(sep:apart f g)(fi:embedding f)(gi:embedding g)
 (T:Tree f M a.lo a.hi)(U:Tree g M b.lo b.hi):
 (f a.lo=g b.lo ∧ f a.hi=g b.hi ∧ word U=word T) ∨
 (f a.lo=g b.hi ∧ f a.hi=g b.lo ∧ word U=oppositeWord (word T)):=by
 rcases matched_orientation a b fi same with ⟨l,h⟩|⟨l,h⟩
 · obtain ⟨k,vl,vh⟩:=rising_from_start complete a b same sep fi gi l
   exact .inl ⟨l,h,arbitrary_rising_word k T U (by grind) (by grind) vl vh⟩
 · let n:=flipAtom b
   have align:sameCarrier a n:=converse_key a n ((same_key a b same).trans (same_key b n (flip_equiv b)))
   have start:f a.lo=flip g n.lo:=by change f a.lo=g (1-(1-b.hi));rw [show 1-(1-b.hi)=b.hi by grind];exact l
   obtain ⟨k,vl,vh⟩:=rising_from_start complete a n align (reversed_separation sep) fi (reversed_embedding gi) start
   have full:=arbitrary_rising_word k T (mirrorTree U) (by grind) (by grind) vl vh
   rw [mirror_symbols] at full
   exact .inr ⟨l,h,(opposite_twice (word U)).symm.trans (congrArg oppositeWord full)⟩
#print axioms oriented_words
end LQG.Kinematics.AnalyticMesh.AtlasGeom

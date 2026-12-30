import LQG.Kinematics.AnalyticMeshCanonicalWord
/-! Restrict an increasing physical change of parameter to arbitrary
finer marked intervals. Its subimages are the full fine atoms, not
sets of matched endpoints. This is the geometric input for arbitrary
refinements of overlapping coarse edge charts. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
structure Rising (f g:R→P)(a b c d:R) where
 v:R→R
 isIncreasing:increasing v a b
 below:0≤c
 above:d≤1
 matchPoint:∀t,closedRange a b t→closedRange c d (v t) ∧ f t=g (v t)
 onto:∀s,closedRange c d s→∃t,closedRange a b t ∧ v t=s
theorem Rising.lt_iff {f g:R→P}{a b c d:R}(k:Rising f g a b c d){x y:R}(hx:closedRange a b x)(hy:closedRange a b y):
 k.v x<k.v y ↔ x<y:=by
 refine ⟨?_,fun p=>k.isIncreasing _ _ hx hy p⟩;intro comp
 by_cases p:x<y;exact p
 by_cases e:x=y
 · subst y;grind
 · have rev:=k.isIncreasing _ _ hy hx (show y<x by grind);grind
theorem Rising.le_iff {f g:R→P}{a b c d:R}(k:Rising f g a b c d){x y:R}(hx:closedRange a b x)(hy:closedRange a b y):
 k.v x≤k.v y ↔ x≤y:=by have U:=k.lt_iff hy hx;grind
structure Subarc {f:R→P}{m:List P}(e:Atom f m)(a b:R):Prop where
 lower:a≤e.lo
 upper:e.hi≤b
theorem Subarc.finishes {f:R→P}{m:List P}{e:Atom f m}{a b:R}(inside:Subarc e a b):
 closedRange a b e.lo ∧ closedRange a b e.hi:=by
 have i:=inside.lower;have j:=inside.upper;have d:=e.direction;constructor <;> constructor <;> grind
theorem Rising.pull {f g:R→P}{a b c d l u s:R}(k:Rising f g a b c d)(hl:closedRange a b l)(hu:closedRange a b u)
 (i:closedRange (k.v l) (k.v u) s):∃t,closedRange l u t ∧ closedRange a b t ∧ k.v t=s:=by
 have l0:=(k.matchPoint l hl).1.1;have u1:=(k.matchPoint u hu).1.2
 obtain ⟨x,bound,eq⟩:=k.onto s (by obtain ⟨p,q⟩:=i;constructor <;> grind)
 have p:k.v l≤k.v x:=eq.symm ▸ i.1;have q:k.v x≤k.v u:=eq.symm ▸ i.2
 exact ⟨x,⟨(k.le_iff hl bound).1 p,(k.le_iff bound hu).1 q⟩,bound,eq⟩
def Rising.subAtom {f g:R→P}{a b c d:R}{m:List P}(k:Rising f g a b c d)(e:Atom f m)(inside:Subarc e a b):Atom g m where
 lo:=k.v e.lo
 hi:=k.v e.hi
 begin0:=by have bound:=(k.matchPoint _ inside.finishes.1).1.1;have H:=k.below;grind
 end1:=by have bound:=(k.matchPoint _ inside.finishes.2).1.2;have H:=k.above;grind
 direction:=k.isIncreasing _ _ inside.finishes.1 inside.finishes.2 e.direction
 left:=(k.matchPoint _ inside.finishes.1).2 ▸ e.left
 right:=(k.matchPoint _ inside.finishes.2).2 ▸ e.right
 free:=by
   intro s h mem;obtain ⟨t,_,bound,eT⟩:=k.pull inside.finishes.1 inside.finishes.2 (closed_of_open h)
   obtain ⟨l,u⟩:=h;rw [←eT] at l u
   apply e.free t ⟨(k.lt_iff inside.finishes.1 bound).1 l,(k.lt_iff bound inside.finishes.2).1 u⟩
   rw [(k.matchPoint t bound).2,eT];exact mem
theorem Rising.subImage {f g:R→P}{a b c d:R}{m:List P}(k:Rising f g a b c d)(e:Atom f m)(inside:Subarc e a b):
 sameCarrier e (k.subAtom e inside):=by
 constructor
 · intro t inE;have ht:=restrict_range inside.lower inside.upper t inE
   exact ⟨k.v t,⟨(k.le_iff inside.finishes.1 ht).2 inE.1,(k.le_iff ht inside.finishes.2).2 inE.2⟩,(k.matchPoint t ht).2⟩
 · intro s inS;obtain ⟨t,hit,ht,eq⟩:=k.pull inside.finishes.1 inside.finishes.2 inS
   exact ⟨t,hit,(eq ▸ (k.matchPoint _ ht).2).symm⟩
theorem refine_atom {f:R→P}{m M:List P}(a:Atom f m)(inj:embedding f)(included:∀p∈m,p∈M):
 Nonempty (Tree f M a.lo a.hi):=by
 obtain ⟨ts,spec⟩:=finite_preimage f inj M
 exact cut_tree f M ts (fun t h=>((spec t).1 h).2) a.begin0 a.end1 a.direction (included _ a.left) (included _ a.right)
   (fun t i h=>(spec t).2 ⟨on_segment a (closed_of_open i),h⟩)
#print axioms Rising.subImage
#print axioms refine_atom
end LQG.Kinematics.AnalyticMesh

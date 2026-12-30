import LQG.Kinematics.AnalyticMeshConnectedAtom
/-! Two elementary pieces on an arbitrary parametric atlas cannot have a
partial overlap: a single interior contact forces equality of the entire
closed spatial carriers. Other pieces meet only at common endpoints.
Both ends of every piece are global spatial marks, not copied times. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete smaller)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
structure Atom (f:R→P)(marks:List P) where
 lo:R
 hi:R
 begin0:0≤lo
 end1:hi≤1
 direction:lo<hi
 left:f lo∈marks
 right:f hi∈marks
 free:∀t,openRange lo hi t→f t∉marks
def certified (f g:R→P)(marks:List P):Prop:=
 ∀t s,segment t→segment s→f t=g s→f t∉marks→commonGerm f g (t,s)
theorem reverse_certified {f g:R→P}{marks:List P}(h:certified f g marks):certified g f marks:=by
 intro s t hs ht eq outside
 have a:=h t s ht hs eq.symm (eq ▸ outside)
 exact ⟨a.2,a.1⟩
theorem on_segment {f:R→P}{marks:List P}(a:Atom f marks){t:R}(h:closedRange a.lo a.hi t):segment t:=by
 have l:=a.begin0;have u:=a.end1;obtain ⟨p,q⟩:=h;constructor <;> grind
theorem closed_of_open {a b t:R}(h:openRange a b t):closedRange a b t:=by obtain ⟨l,u⟩:=h;constructor <;> grind
theorem hit_interior {f g:R→P}{marks:List P}(a:Atom f marks)(b:Atom g marks){t s:R}(i:openRange a.lo a.hi t)
 (j:closedRange b.lo b.hi s)(eq:f t=g s):openRange b.lo b.hi s:=by
 have fresh:=a.free t i
 have n:s≠b.lo:=fun e=>fresh ((eq.trans (congrArg g e)).symm ▸ b.left)
 have m:s≠b.hi:=fun e=>fresh ((eq.trans (congrArg g e)).symm ▸ b.right)
 obtain ⟨l,u⟩:=j;constructor <;> grind
theorem connected_contact (complete:orderComplete R){f g:R→P}{marks:List P}(a:Atom f marks)(b:Atom g marks)
 (continuous:apart f g)(cert:certified f g marks){x:R}(start:openRange a.lo a.hi x)(hit:reaches f g b.lo b.hi x):
 ∀t,closedRange a.lo a.hi t→reaches f g b.lo b.hi t:=by
 let P0:=reaches f g b.lo b.hi
 have miss (t:R)(absent:¬P0 t):∃d:R,0<d ∧ ∀u,near d t u→¬P0 u:=
   misses_open complete f g continuous b.begin0 b.end1 absent
 have localP:stableOn P0 (openRange a.lo a.hi):=by
   intro t inside;by_cases known:P0 t
   · obtain ⟨s,bnd,eq⟩:=known
     have int:=hit_interior a b inside bnd eq
     obtain ⟨sl,su⟩:=int
     obtain ⟨e,ep,el,eh⟩:=smaller (s-b.lo) (b.hi-s) (by grind) (by grind)
     have germ:=cert t s (on_segment a (closed_of_open inside)) (on_segment b bnd) eq (a.free t inside)
     obtain ⟨d,dp,follow⟩:=germ.1 e ep
     refine ⟨d,dp,?_⟩;intro y _ nbhd
     obtain ⟨v,hv,matchV⟩:=follow y nbhd
     have k:closedRange b.lo b.hi v:=by dsimp [near] at hv;constructor <;> grind
     exact ⟨fun _=>⟨v,k,matchV⟩,fun _=>⟨s,bnd,eq⟩⟩
   · obtain ⟨d,dp,no⟩:=miss t known
     exact ⟨d,dp,fun y _ nbhd=>⟨fun p=>False.elim (known p),fun p=>False.elim (no y nbhd p)⟩⟩
 exact endpoint_closure P0 a.lo a.hi a.direction (open_constant complete P0 localP start hit) miss
def sameCarrier {f g:R→P}{m:List P}(a:Atom f m)(b:Atom g m):Prop:=
 (∀t,closedRange a.lo a.hi t→reaches f g b.lo b.hi t) ∧
 (∀s,closedRange b.lo b.hi s→reaches g f a.lo a.hi s)
def jointEnds {f g:R→P}{m:List P}(a:Atom f m)(b:Atom g m):Prop:=
 ∀t s,closedRange a.lo a.hi t→closedRange b.lo b.hi s→f t=g s→
 (t=a.lo ∨ t=a.hi) ∧ (s=b.lo ∨ s=b.hi)
theorem nonoverlap (complete:orderComplete R){f g:R→P}{m:List P}(a:Atom f m)(b:Atom g m)
 (continuous:apart f g)(cert:certified f g m):sameCarrier a b ∨ jointEnds a b:=by
 by_cases H:∃t,openRange a.lo a.hi t ∧ reaches f g b.lo b.hi t
 · obtain ⟨t,i,s,j,e⟩:=H;exact .inl ⟨connected_contact complete a b continuous cert i ⟨s,j,e⟩,
     connected_contact complete b a (swap_apart continuous) (reverse_certified cert) (hit_interior a b i j e) ⟨t,closed_of_open i,e.symm⟩⟩
 · right;intro t s hi hj eq
   have boundary:t=a.lo ∨ t=a.hi:=by
     by_cases l:t=a.lo;exact .inl l
     by_cases u:t=a.hi;exact .inr u
     have it:openRange a.lo a.hi t:=by obtain ⟨p,q⟩:=hi;constructor <;> grind
     exact False.elim (H ⟨t,it,s,hj,eq⟩)
   refine ⟨boundary,?_⟩
   by_cases l:s=b.lo;exact .inl l
   by_cases u:s=b.hi;exact .inr u
   have inside:openRange b.lo b.hi s:=by obtain ⟨p,q⟩:=hj;constructor <;> grind
   apply False.elim;apply b.free s inside;rw [←eq]
   rcases boundary with a0|a1
   · exact a0 ▸ a.left
   · exact a1 ▸ a.right
#print axioms connected_contact
#print axioms nonoverlap
end LQG.Kinematics.AnalyticMesh

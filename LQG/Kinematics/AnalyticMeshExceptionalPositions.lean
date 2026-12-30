import LQG.Kinematics.AnalyticMeshFiniteContactPatches
/-! Turn the local analytic alternatives into a genuinely finite set of
exceptional *spatial positions*. A common analytic germ is two locally
surjective continuous reparametrizations; a contact with no such germ
must be among the finite marks. No carrier-global graph chart is used. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete smaller)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def around (r:R)(c q:R×R):Prop:=near r c.1 q.1 ∧ near r c.2 q.2
def meets (f g:R→P)(p:R×R):Prop:=f p.1=g p.2
def follows (f g:R→P)(t s:R):Prop:=∀e:R,0<e→∃d:R,0<d ∧
 ∀u,near d t u→∃v,near e s v ∧ f u=g v
def commonGerm (f g:R→P)(p:R×R):Prop:=follows f g p.1 p.2 ∧ follows g f p.2 p.1
def localAlternative (f g:R→P):Prop:=∀p:R×R,square p→∃r:R,0<r ∧
 ∀q:R×R,around r p q→meets f g q→q=p ∨ commonGerm f g q
theorem exceptional_positions (complete:orderComplete R)(f g:R→P)(localAlt:localAlternative f g):
 ∃marks:List P,∀t s,segment t→segment s→f t=g s→f t∈marks ∨ commonGerm f g (t,s):=by
 classical
 let width:=fun p:R×R=>if H:square p then Classical.choose (localAlt p H) else 1
 have spec (p:R×R)(H:square p):0<width p ∧ ∀q,around (width p) p q→meets f g q→q=p ∨ commonGerm f g q:=by
   dsimp [width];rw [dif_pos H];exact Classical.choose_spec (localAlt p H)
 obtain ⟨bank,inter,cov⟩:=finite_rectangle complete width (fun p h=>(spec p h).1)
 refine ⟨bank.map (fun c=>f c.1),?_⟩;intro t s ht hs eq
 obtain ⟨c,mem,nbhd⟩:=cov (t,s) ⟨ht,hs⟩
 rcases (spec c (inter _ mem)).2 (t,s) nbhd eq with point|germ
 · exact .inl (List.mem_map.mpr ⟨c,mem,congrArg (fun c:R×R=>f c.1) point.symm⟩)
 · exact .inr germ
def continuouslyAt (f:R→R)(x:R):Prop:=∀e:R,0<e→∃d:R,0<d ∧ ∀u,near d x u→near e (f x) (f u)
theorem subwindow (r c x:R)(within:near r c x):∃d:R,0<d ∧ ∀y,near d x y→near r c y:=by
 obtain ⟨l,h⟩:=within
 obtain ⟨d,dp,a,b⟩:=smaller (x-(c-r)) ((c+r)-x) (by grind) (by grind)
 refine ⟨d,dp,?_⟩;intro y lo;dsimp [near] at *;grind
theorem rename_one (f g:R→P)(V:R→R)(r c t s:R)(inside:near r c t)
 (matching:∀u,near r c u→f u=g (V u))(atHit:V t=s)(Vcts:continuouslyAt V t):follows f g t s:=by
 intro e ep;obtain ⟨b,bp,stable⟩:=subwindow r c t inside
 obtain ⟨a,ap,close⟩:=Vcts e ep
 obtain ⟨d,dp,da,db⟩:=smaller a b ap bp;refine ⟨d,dp,?_⟩;intro u hu
 have x:near a t u:=by dsimp [near] at *;grind
 have y:near b t u:=by dsimp [near] at *;grind
 exact ⟨V u,atHit ▸ close u x,matching u (stable u y)⟩
theorem chart_common (f g:R→P)(toB toA:R→R)(r:R)(c:R×R)
 (forward:∀t,near r c.1 t→f t=g (toB t) ∧ continuouslyAt toB t)
 (backward:∀s,near r c.2 s→g s=f (toA s) ∧ continuouslyAt toA s)
 (identity:∀q,around r c q→meets f g q→toB q.1=q.2 ∧ toA q.2=q.1):
 ∀q,around r c q→meets f g q→commonGerm f g q:=by
 intro q h eq;obtain ⟨a,b⟩:=identity _ h eq
 exact ⟨rename_one f g toB r c.1 q.1 q.2 h.1 (fun t z=>(forward t z).1) a (forward q.1 h.1).2,
        rename_one g f toA r c.2 q.2 q.1 h.2 (fun s z=>(backward s z).1) b (backward q.2 h.2).2⟩
#print axioms exceptional_positions
#print axioms chart_common
end LQG.Kinematics.AnalyticMesh

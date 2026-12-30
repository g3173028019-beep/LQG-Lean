import LQG.Kinematics.AnalyticMeshCommonProjection
import LQG.Kinematics.PolymerWilsonSeparatingMembrane
/-! A finite family of *genuine local contact patches* covers the whole
pair of compact edge domains, including their endpoints. Prove the two-
parameter Heine--Borel step from ordinary real order completeness. No
global shared chart or bounded number of branches is presumed. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete smaller)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def segment (x:R):Prop:=0≤x ∧ x≤1
def near (r c x:R):Prop:=c-r<x ∧ x<c+r
def lineCover (radius:R→R)(x:R)(ss:List R):Prop:=
 ∀y,0≤y→y≤x→∃a∈ss,near (radius a) a y
theorem finite_line (complete:orderComplete R)(radius:R→R)(pos:∀x,segment x→0<radius x):
 ∃ss:List R,(∀a∈ss,segment a) ∧ lineCover radius 1 ss:=by
 let good:=fun x:R=>segment x ∧ ∃ss:List R,(∀a∈ss,segment a) ∧ lineCover radius x ss
 have s0:segment (0:R):=⟨by grind,by grind⟩
 have zero:good 0:=by
   refine ⟨s0,[0],by simpa using s0,?_⟩
   intro y yl yh;refine ⟨0,by simp,?_⟩;have e:=pos 0 s0;dsimp [near];grind
 obtain ⟨c,upper,lub⟩:=complete good ⟨0,zero⟩ ⟨1,fun _ h=>h.1.2⟩
 have hC:segment c:=⟨upper 0 zero,lub 1 (fun _ h=>h.1.2)⟩
 have positive:=pos c hC
 have earlier:∃x,good x ∧ c-radius c<x:=by
   by_cases e:∃x,good x ∧ c-radius c<x
   · exact e
   · have u:∀x,good x→x≤c-radius c:=by intro x h;by_cases q:x≤c-radius c;exact q;exact False.elim (e ⟨x,h,by grind⟩)
     have k:=lub _ u;grind
 obtain ⟨x,hg,left⟩:=earlier
 obtain ⟨l,inside,coverage⟩:=hg.2
 have grow:∀y,segment y→y<c+radius c→good y:=by
   intro y bounds right
   refine ⟨bounds,c::l,?_,?_⟩
   · intro a mem;rcases List.mem_cons.mp mem with rfl|h
     · exact hC
     · exact inside a h
   · intro z z0 zy;by_cases p:z≤x
     · obtain ⟨a,h,k⟩:=coverage z z0 p;exact ⟨a,List.mem_cons_of_mem _ h,k⟩
     · exact ⟨c,List.mem_cons_self,by dsimp [near];grind⟩
 have last:c=1:=by
   by_cases h:c=1
   · exact h
   · have left:0<1-c:=by have hi:=hC.2;grind
     obtain ⟨e,ep,ec,er⟩:=smaller (radius c) (1-c) positive left
     have y:=grow (c+e) ⟨by have l:=hC.1;grind,by grind⟩ (by grind)
     have over:=upper _ y;grind
 exact (grow 1 ⟨by grind,by grind⟩ (by grind)).2
theorem below_all {A:Type}(l:List A)(f:A→R)(pos:∀a∈l,0<f a):
 ∃d:R,0<d ∧ ∀a∈l,d≤f a:=by
 induction l with
 | nil=>exact ⟨1,by grind,by simp⟩
 | cons a l ih=>
  obtain ⟨e,ep,b⟩:=ih (fun a i=>pos a (by simp [i]))
  obtain ⟨d,dp,da,de⟩:=smaller (f a) e (pos _ (by simp)) ep
  refine ⟨d,dp,?_⟩;intro x u;rcases List.mem_cons.mp u with rfl|i <;> first | grind | (have k:=b _ i;grind)
def square (p:R×R):Prop:=segment p.1 ∧ segment p.2
def patch (radius:R×R→R)(p q:R×R):Prop:=near (radius p) p.1 q.1 ∧ near (radius p) p.2 q.2
theorem finite_rectangle (complete:orderComplete R)(radius:R×R→R)(pos:∀p,square p→0<radius p):
 ∃bank:List (R×R),(∀c∈bank,square c) ∧ ∀q,square q→∃c∈bank,patch radius c q:=by
 classical
 let vertical:=fun x:R=>if h:segment x then Classical.choose (finite_line complete (fun s=>radius (x,s))
   (fun s b=>pos (x,s) ⟨h,b⟩)) else []
 have vOk (x:R)(h:segment x):(∀s∈vertical x,segment s) ∧ lineCover (fun s=>radius (x,s)) 1 (vertical x):=by
   dsimp [vertical];rw [dif_pos h];exact Classical.choose_spec (finite_line complete (fun s=>radius (x,s)) (fun s b=>pos (x,s) ⟨h,b⟩))
 let width:=fun x:R=>if hx:segment x then Classical.choose (below_all (vertical x) (fun s=>radius (x,s))
   (fun s h=>pos (x,s) ⟨hx,(vOk x hx).1 s h⟩)) else 1
 have wOk (x:R)(h:segment x):0<width x ∧ ∀s∈vertical x,width x≤radius (x,s):=by
   dsimp [width];rw [dif_pos h];exact Classical.choose_spec (below_all (vertical x) (fun s=>radius (x,s)) (fun s q=>pos (x,s) ⟨h,(vOk x h).1 s q⟩))
 obtain ⟨columns,inCol,cov⟩:=finite_line complete width (fun x h=>(wOk x h).1)
 refine ⟨columns.flatMap (fun x=>(vertical x).map (fun y=>(x,y))),?_,?_⟩
 · intro p mem;obtain ⟨x,h,k⟩:=List.mem_flatMap.mp mem;obtain ⟨y,b,rfl⟩:=List.mem_map.mp k
   exact ⟨inCol _ h,(vOk x (inCol _ h)).1 _ b⟩
 · intro q h;obtain ⟨x,m,hx⟩:=cov q.1 h.1.1 h.1.2
   have xi:=inCol _ m
   obtain ⟨y,j,hy⟩:=(vOk x xi).2 q.2 h.2.1 h.2.2
   have w:=(wOk x xi).2 y j
   refine ⟨(x,y),List.mem_flatMap.mpr ⟨x,m,List.mem_map.mpr ⟨y,j,rfl⟩⟩,?_,hy⟩
   dsimp [near] at hx ⊢;grind
#print axioms finite_line
#print axioms finite_rectangle
end LQG.Kinematics.AnalyticMesh

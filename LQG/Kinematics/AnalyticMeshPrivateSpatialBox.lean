import LQG.Kinematics.AnalyticMeshFiniteChartBasis
/-! Positive spatial clearance for private smearing on genuinely local graph
arcs. A parameter separation alone does not bound how close a distant
portion of the same bent arc or a different embedded arc may come. -/
namespace LQG.Kinematics.AnalyticMesh
open Lean.Grind Polymer.Tetra
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete smaller)
variable {R:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
def box (d:R)(p q:V R):Prop:=near d p.x q.x ∧ near d p.y q.y ∧ near d p.z q.z
theorem box_mono {a b:R}{p q:V R}(ab:a≤b)(h:box a p q):box b p q:=by
 obtain ⟨⟨xl,xu⟩,⟨yl,yu⟩,⟨zl,zu⟩⟩:=h;unfold box near;exact ⟨⟨by grind,by grind⟩,⟨by grind,by grind⟩,by grind,by grind⟩
theorem scalar_clear (g:R→R)(p t:R)(h:g t≠p)(c:continuouslyAt g t):
 ∃a:R,0<a ∧ ∀s,near a t s→¬near a p (g s):=by
 let line:=fun s:R=>p+s
 have cont:continuouslyAt line 0:=by
   intro d pos;exact ⟨d,pos,fun u h=>by dsimp [line,near] at *;constructor <;> grind⟩
 by_cases high:p<g t
 · obtain ⟨d,dp,k⟩:=scalar_lt_window line g 0 t cont c (by dsimp [line];grind)
   exact ⟨d,dp,fun s hs q=>by have bad:=k (g s-p) s (by dsimp [near] at *;grind) hs;dsimp [line] at bad;grind⟩
 · obtain ⟨d,dp,k⟩:=scalar_lt_window g line t 0 c cont (by dsimp [line];grind)
   exact ⟨d,dp,fun s hs q=>by have bad:=k s (g s-p) hs (by dsimp [near] at *;grind);dsimp [line] at bad;grind⟩
theorem coordinate_clear (g:R→V R)(p:V R)(s:R)(no:g s≠p)(c:pathContinuous g):
 ∃a:R,0<a ∧ ∀u,near a s u→¬box a p (g u):=by
 by_cases X:(g s).x=p.x
 · by_cases Y:(g s).y=p.y
   · obtain ⟨a,ap,k⟩:=scalar_clear (fun t=>(g t).z) p.z s (fun h=>no (V.ext X Y h)) (c.2.2 s)
     exact ⟨a,ap,fun u n h=>k u n h.2.2⟩
   · obtain ⟨a,ap,k⟩:=scalar_clear (fun t=>(g t).y) p.y s Y (c.2.1 s)
     exact ⟨a,ap,fun u n h=>k u n h.2.1⟩
 · obtain ⟨a,ap,k⟩:=scalar_clear (fun t=>(g t).x) p.x s X (c.1 s)
   exact ⟨a,ap,fun u n h=>k u n h.1⟩
theorem compact_spatial_clear (complete:orderComplete R)(g:R→V R)(c:pathContinuous g)(p:V R)
 {b e:R}(beg:0≤b)(fin:e≤1)(absent:∀s,closedRange b e s→g s≠p):
 ∃a:R,0<a ∧ ∀u,closedRange b e u→¬box a p (g u):=by
 classical
 have loc (s:R):∃a:R,0<a ∧ ∀u,near a s u→closedRange b e u→¬box a p (g u):=by
   by_cases j:closedRange b e s
   · obtain ⟨r,rp,k⟩:=coordinate_clear g p s (absent s j) c
     exact ⟨r,rp,fun u n _=>k u n⟩
   · obtain ⟨r,rp,k⟩:=neighborhood_outside j;exact ⟨r,rp,fun u n h=>False.elim (k u n h)⟩
 let width:=fun s=>Classical.choose (loc s)
 have W (s:R):0<width s ∧ ∀u,near (width s) s u→closedRange b e u→¬box (width s) p (g u):=Classical.choose_spec (loc s)
 obtain ⟨bank,_,covers⟩:=finite_line complete width (fun s _=>(W s).1)
 obtain ⟨a,ap,aw⟩:=below_all bank width (fun s _=>(W s).1)
 refine ⟨a,ap,?_⟩;intro u h nh;obtain ⟨s,mem,hn⟩:=covers u (by have l:=h.1;grind) (by have r:=h.2;grind)
 exact (W s).2 _ hn h (box_mono (aw s mem) nh)
#print axioms compact_spatial_clear
end LQG.Kinematics.AnalyticMesh

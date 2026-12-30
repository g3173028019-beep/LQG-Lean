import LQG.Kinematics.AnalyticMeshManifoldKolmogorov
/-! Private physical neighborhoods in an arbitrary Hausdorff spatial
manifold. Compact parameter intervals plus Hausdorff separation produce
an actual neighborhood excluding a whole closed remote edge. No global
distance, tube metric or extension of a chart off its true domain. -/
namespace LQG.Kinematics.AnalyticMesh.AtlasGeom
open Lean.Grind
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
variable {R P:Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
structure HoodOps (S:Space P):Prop where
 whole:∀p,S.hood p (fun _=>True)
 meet:∀p U V,S.hood p U→S.hood p V→S.hood p (fun q=>U q∧V q)
 larger:∀p U V,S.hood p U→(∀x,U x→V x)→S.hood p V
 here:∀p U,S.hood p U→U p
theorem finite_hoods {A:Type}{S:Space P}(ops:HoodOps S)(p:P)(l:List A)(W:A→P→Prop)(ok:∀a∈l,S.hood p (W a)):
 S.hood p (fun q=>∀a∈l,W a q):=by
 induction l with
 | nil=>exact ops.larger p _ _ (ops.whole p) (by intro x _;simp)
 | cons a xs ih=>
   have both:=ops.meet p _ _ (ok a List.mem_cons_self) (ih (fun z h=>ok z (List.mem_cons_of_mem a h)))
   apply ops.larger p _ _ both
   intro x h b mem;rcases List.mem_cons.mp mem with rfl|member;exact h.1;exact h.2 b member
theorem closed_arc_clear (complete:orderComplete R){S:Space P}(ops:HoodOps S)(g:R→P)(c:ContinuousInto S g)
 (p:P){l h:R}(beg:0≤l)(fin:h≤1)(apartP:∀s,closedRange l h s→p≠g s):
 ∃U:P→Prop,S.hood p U ∧ ∀s,closedRange l h s→¬U (g s):=by
 classical
 have localH (s:R):∃U:P→Prop,∃r:R,S.hood p U ∧ 0<r ∧ ∀v,near r s v→closedRange l h v→¬U (g v):=by
   by_cases j:closedRange l h s
   · obtain ⟨U,V,nu,nv,dis⟩:=S.hausdorff _ _ (apartP s j)
     obtain ⟨r,rp,w⟩:=c s V nv;exact ⟨U,r,nu,rp,fun v hv _ hit=>dis _ hit (w v hv)⟩
   · obtain ⟨r,rp,away⟩:=neighborhood_outside j
     exact ⟨fun _=>True,r,ops.whole p,rp,fun v hv inW=>False.elim (away v hv inW)⟩
 let U:=fun s=>Classical.choose (localH s)
 let radius:=fun s=>Classical.choose (Classical.choose_spec (localH s))
 have spec (s:R):S.hood p (U s) ∧ 0<radius s ∧ ∀v,near (radius s) s v→closedRange l h v→¬U s (g v):=
   Classical.choose_spec (Classical.choose_spec (localH s))
 obtain ⟨bank,_,covers⟩:=finite_line complete radius (fun s _=>(spec s).2.1)
 refine ⟨_,finite_hoods ops p bank U (fun s _=>(spec s).1),?_⟩;intro v hv included
 obtain ⟨s,mem,n⟩:=covers v (by have q:=hv.1;grind) (by have q:=hv.2;grind)
 exact (spec s).2.2 v n hv (included s mem)
theorem own_remote_clear (complete:orderComplete R){S:Space P}(ops:HoodOps S)(e:Edge S R){m:List P}(a:Atom e.path m)
 (t:R)(inside:openRange a.lo a.hi t)(δ:R)(pos:0<δ):
 ∃U:P→Prop,S.hood (e.path t) U ∧ ∀v,closedRange a.lo a.hi v→U (e.path v)→near δ t v:=by
 have phys:=on_segment a (closed_of_open inside)
 have left (s:R)(h:closedRange a.lo (t-δ) s):e.path t≠e.path s:=by
   have hi:=h.2;intro eq;have same:=e.embedded t s phys (on_segment a ⟨h.1,by have q:=inside.2;grind⟩) eq;grind
 have right (s:R)(h:closedRange (t+δ) a.hi s):e.path t≠e.path s:=by
   have lo:=h.1;intro eq;have same:=e.embedded t s phys (on_segment a ⟨by have q:=inside.1;grind,h.2⟩) eq;grind
 obtain ⟨W,wu,outL⟩:=closed_arc_clear complete ops e.path e.continuous _ a.begin0 (show t-δ≤1 by have q:=phys.2;grind) left
 obtain ⟨V,vu,outR⟩:=closed_arc_clear complete ops e.path e.continuous _ (show 0≤t+δ by have q:=phys.1;grind) a.end1 right
 refine ⟨_,ops.meet _ W V wu vu,?_⟩;intro v h live
 constructor
 · by_cases p:t-δ<v;exact p;exact False.elim (outL v ⟨h.1,by grind⟩ live.1)
 · by_cases p:v<t+δ;exact p;exact False.elim (outR v ⟨by grind,h.2⟩ live.2)
#print axioms closed_arc_clear
#print axioms own_remote_clear
end LQG.Kinematics.AnalyticMesh.AtlasGeom

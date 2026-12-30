import LQG.Kinematics.AnalyticMeshFluxGraph
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Tactic.Linarith
/-! Concrete ordinary real analytic embedded paths. This file is the
pinned-Mathlib adapter, separate from the stock-core receipts. Edges
are analytic *across* each endpoint, globally continuous as total
functions, and injective only on their physical parameter interval. -/
noncomputable section
namespace LQG.Kinematics.AnalyticMesh.RealEdges
open Filter Set
open scoped Topology
open LQG.Kinematics.Polymer.Tetra
open LQG.Kinematics.Polymer.Bond.Dressed.Four.Cell.Neighbor.Spatial.Cage.Membrane (orderComplete)
theorem real_complete:orderComplete ℝ:=by
 intro p non up;let S:Set ℝ:={x|p x}
 have h:S.Nonempty:=non
 have b:BddAbove S:=by obtain ⟨y,hy⟩:=up;exact ⟨y,fun _ hx=>hy _ hx⟩
 have lub:=isLUB_csSup h b
 exact ⟨sSup S,fun _ hx=>lub.1 hx,fun _ bound=>lub.2 (fun _ hx=>bound _ hx)⟩
private theorem dist_window {r t s:ℝ}:near r t s ↔ dist s t<r:=by
 rw [Real.dist_eq,abs_lt];unfold near;constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
private theorem ev_real {x:ℝ}{P:ℝ→Prop}(h:∀ᶠ z in 𝓝 x,P z):ev x P:=by
 obtain ⟨d,dp,k⟩:=Metric.eventually_nhds_iff.mp h;exact ⟨d,dp,fun _ n=>k (dist_window.mp n)⟩
private theorem continuous_real {f:ℝ→ℝ}{t:ℝ}(c:ContinuousAt f t):continuouslyAt f t:=by
 intro e ep;obtain ⟨d,dp,k⟩:=(Metric.continuousAt_iff.mp c) e ep
 exact ⟨d,dp,fun _ h=>dist_window.mpr (k (dist_window.mp h))⟩
def germ (F:ℝ→V ℝ)(t:ℝ):Prop:=
 AnalyticAt ℝ (fun u=>(F u).x) t ∧ AnalyticAt ℝ (fun u=>(F u).y) t ∧ AnalyticAt ℝ (fun u=>(F u).z) t
def velocity (F:ℝ→V ℝ)(t:ℝ):V ℝ:=
 ⟨deriv (fun u=>(F u).x) t,deriv (fun u=>(F u).y) t,deriv (fun u=>(F u).z) t⟩
structure Edge where
 path:ℝ→V ℝ
 x:Continuous (fun t=>(path t).x)
 y:Continuous (fun t=>(path t).y)
 z:Continuous (fun t=>(path t).z)
 extendsAcross:∀t,segment t→germ path t
 immersion:∀t,segment t→regular (velocity path t)
 embedded:embedding path
theorem Edge.continuous (e:Edge):pathContinuous e.path:=
 ⟨fun _=>continuous_real e.x.continuousAt,fun _=>continuous_real e.y.continuousAt,fun _=>continuous_real e.z.continuousAt⟩
private theorem projected {F:ℝ→V ℝ}{t:ℝ}(z:ℝ)(ok:germ F t):
 AnalyticAt ℝ (fun u=>project z (F u)) t ∧ deriv (fun u=>project z (F u)) t=project z (velocity F t):=by
 obtain ⟨x,y,w⟩:=ok
 have a:AnalyticAt ℝ (fun _ :ℝ=>z) t:=analyticAt_const
 have b:AnalyticAt ℝ (fun _ :ℝ=>z*z) t:=analyticAt_const
 exact ⟨(x.add (a.mul y)).add (b.mul w),
   ((x.hasStrictDerivAt.hasDerivAt.add (y.hasStrictDerivAt.hasDerivAt.const_mul z)).add
      (w.hasStrictDerivAt.hasDerivAt.const_mul (z*z))).deriv⟩
def chart {F:ℝ→V ℝ}{t z:ℝ}(a:AnalyticAt ℝ (fun u=>project z (F u)) t)
 (d:deriv (fun u=>project z (F u)) t≠0):CoordInverse (project z) F t where
 inv:=a.hasStrictDerivAt.localInverse _ _ _ d
 left:=ev_real (HasStrictDerivAt.eventually_left_inverse ..)
 directCts:=ev_real (a.eventually_continuousAt.mono fun _ c=>continuous_real c)
 inverseCts:=ev_real ((a.analyticAt_localInverse d).eventually_continuousAt.mono fun _ c=>continuous_real c)
private theorem scalar_test {a b:ℝ→ℝ}{z:ℝ}(A:AnalyticAt ℝ a z)(B:AnalyticAt ℝ b z):
 ev z (fun q=>a q=b q) ∨ ev z (fun q=>a q=b q→q=z):=by
 rcases A.eventually_eq_or_eventually_ne B with all|isolated
 · exact .inl (ev_real all)
 · rw [eventually_nhdsWithin_iff] at isolated
   right;apply ev_real;filter_upwards [isolated] with q h eq
   by_contra ne;exact h (by simpa using ne) eq
private theorem trace_test {f g:ℝ→V ℝ}{t s z:ℝ}{a b:ℝ→ℝ}
 (F:germ f t)(G:germ g s)(A:AnalyticAt ℝ a z)(B:AnalyticAt ℝ b z)(ax:a z=t)(bx:b z=s):
 coincidentOrIsolated f g a b z:=by
 rw [←ax] at F;rw [←bx] at G
 have X:=scalar_test (F.1.comp A) (G.1.comp B)
 have Y:=scalar_test (F.2.1.comp A) (G.2.1.comp B)
 have Z:=scalar_test (F.2.2.comp A) (G.2.2.comp B)
 rcases X with x|i
 · rcases Y with y|j
   · rcases Z with w|k
     · exact .inl (ev.map (ev.both x (ev.both y w)) (fun _ h=>V.ext h.1 h.2.1 h.2.2))
     · exact .inr (ev.map k (fun _ n h=>n (congrArg V.z h)))
   · exact .inr (ev.map j (fun _ n h=>n (congrArg V.y h)))
 · exact .inr (ev.map i (fun _ n h=>n (congrArg V.x h)))
theorem contacts (F G:Edge):localAlternative F.path G.path:=by
 intro p sq;let t:=p.1;let s:=p.2
 change ∃r:ℝ,0<r ∧ ∀q,around r (t,s) q→meets F.path G.path q→q=(t,s) ∨ commonGerm F.path G.path q
 by_cases meeting:F.path t=G.path s
 · let v:=velocity F.path t;let w:=velocity G.path s
   have regs:∀u∈[v,w],regular u:=by
     intro u h;simp only [List.mem_cons,List.not_mem_nil,or_false] at h
     rcases h with rfl|rfl;exact F.immersion _ sq.1;exact G.immersion _ sq.2
   obtain ⟨z,live⟩:=common_coord [v,w] regs
   have hF:=F.extendsAcross t sq.1;have hG:=G.extendsAcross s sq.2
   obtain ⟨a,ad⟩:=projected z hF;obtain ⟨b,bd⟩:=projected z hG
   have an:deriv (fun u=>project z (F.path u)) t≠0:=by rw [ad];exact live v (by simp)
   have bn:deriv (fun u=>project z (G.path u)) s≠0:=by rw [bd];exact live w (by simp)
   let A:=chart a an;let B:=chart b bn
   have e:=congrArg (project z) meeting
   have ca:AnalyticAt ℝ A.inv (project z (F.path t)):=a.analyticAt_localInverse an
   have cb:AnalyticAt ℝ B.inv (project z (F.path t)):=e.symm ▸ b.analyticAt_localInverse bn
   have baseB:B.inv (project z (F.path t))=s:=(congrArg B.inv e).trans B.left.here
   exact inverse_chart_meeting A B meeting (trace_test hF hG ca cb A.left.here baseB)
 · obtain ⟨d,dp,no⟩:=vector_apart _ _ F.continuous G.continuous t s meeting
   exact ⟨d,dp,fun q n meet=>False.elim (no q.1 q.2 n.1 n.2 meet)⟩
theorem common_finite_graph (edges:List Edge)(vertices:List (V ℝ)):
 ∃m:List (V ℝ),(∀x∈vertices,x∈m) ∧ (∀e∈edges,Nonempty (Tree e.path m 0 1)) ∧
 (∀e∈edges,∀h∈edges,∀a:Atom e.path m,∀b:Atom h.path m,sameCarrier a b ∨ jointEnds a b):=
 finite_family real_complete Edge.path edges vertices (fun e _=>e.continuous) (fun e _=>e.embedded) (fun e _ h _=>contacts e h)
def spacePoint (p:V ℝ):ℝ×(ℝ×ℝ):=(p.x,p.y,p.z)
structure Surface where
 level:ℝ×(ℝ×ℝ)→ℝ
 analytic:AnalyticOnNhd ℝ level univ
 regularValue:∀p,level p=0→fderiv ℝ level p≠0
def levelOf (s:Surface)(p:V ℝ):ℝ:=s.level (spacePoint p)
theorem Surface.test (s:Surface)(e:Edge):levelTest (fun t=>levelOf s (e.path t)):=by
 intro t ht;obtain ⟨x,y,z⟩:=e.extendsAcross t ht
 have f:AnalyticAt ℝ (fun u=>spacePoint (e.path u)) t:=x.prod (y.prod z)
 have h:AnalyticAt ℝ (fun u=>levelOf s (e.path u)) t:=(s.analytic _ (Set.mem_univ _)).comp f
 exact scalar_test h (analyticAt_const:AnalyticAt ℝ (fun _ :ℝ=>0) t)
theorem Surface.cont (s:Surface)(e:Edge):Continuous (fun t=>levelOf s (e.path t)):=by
 have c:Continuous s.level:=continuous_iff_continuousAt.mpr (fun p=>(s.analytic _ (mem_univ p)).continuousAt)
 exact c.comp (e.x.prodMk (e.y.prodMk e.z))
theorem common_flux_graph (es:List Edge)(surfaces:List Surface)(wanted:List (V ℝ)):
 ∃m:List (V ℝ),(∀p∈wanted,p∈m) ∧ (∀e∈es,Nonempty (Tree e.path m 0 1)) ∧
 (∀e∈es,∀g∈es,∀a:Atom e.path m,∀b:Atom g.path m,sameCarrier a b ∨ jointEnds a b) ∧
 (∀e∈es,∀s∈surfaces,∀a:Atom e.path m,surfaceAdapted e.path (levelOf s) a):=
 graph_and_surfaces real_complete Edge.path levelOf es surfaces wanted (fun e _=>e.continuous)
 (fun e _=>e.embedded) (fun e _ g _=>contacts e g) (fun e _ s _=>s.test e)
 (fun e _ s _ _=>continuous_real (s.cont e).continuousAt)
#print axioms common_flux_graph
#print axioms contacts
#print axioms common_finite_graph
/-- Local form used when neither full edge stays in a single manifold chart.
No global continuity, embedding or regularity outside these two germs required. -/
theorem incident_germ (F G:ℝ→V ℝ)(t s:ℝ)(meeting:F t=G s)
 (hF:germ F t)(hG:germ G s)(regF:regular (velocity F t))(regG:regular (velocity G s)):
 ∃r:ℝ,0<r ∧ ∀q,around r (t,s) q→meets F G q→q=(t,s) ∨ commonGerm F G q:=by
 let v:=velocity F t;let w:=velocity G s
 obtain ⟨z,live⟩:=common_coord [v,w] (by
   intro u h;simp only [List.mem_cons,List.not_mem_nil,or_false] at h
   rcases h with rfl|rfl;exact regF;exact regG)
 obtain ⟨a,ad⟩:=projected z hF;obtain ⟨b,bd⟩:=projected z hG
 have an:deriv (fun u=>project z (F u)) t≠0:=by rw [ad];exact live v (by simp)
 have bn:deriv (fun u=>project z (G u)) s≠0:=by rw [bd];exact live w (by simp)
 let A:=chart a an;let B:=chart b bn
 have e:=congrArg (project z) meeting
 have ca:AnalyticAt ℝ A.inv (project z (F t)):=a.analyticAt_localInverse an
 have cb:AnalyticAt ℝ B.inv (project z (F t)):=e.symm ▸ b.analyticAt_localInverse bn
 have baseB:B.inv (project z (F t))=s:=(congrArg B.inv e).trans B.left.here
 exact inverse_chart_meeting A B meeting (trace_test hF hG ca cb A.left.here baseB)

end LQG.Kinematics.AnalyticMesh.RealEdges


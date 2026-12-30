import LQG.Kinematics.DigonUnoriented
/-! Gauge-invariant spin loops and their actual unitary transport under
every ambient homeomorphism preserving this carrier category. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Digon
open PL MeasureTheory
open Symmetry (G)
set_option backward.isDefEq.respectTransparency false
theorem ends (L:Lens) (i s t:Fin 2):start (path L i s t)=L.v s ∧ finish (path L i s t)=L.v t:=by
  rw [path];simpa only [point_coord (L.onc i s),point_coord (L.onc i t)] using realize_ends (L.c i) (coord (L.c i) (L.v s)) (coord (L.c i) (L.v t))
theorem gauge_raw (L:Lens) (g:Point→SU2) (a:Edge→SU2):raw L (graph.gauge g a)=g (L.v 0)*raw L a*(g (L.v 0))⁻¹:=by
  simp only [raw,Graph.gauge,graph,(ends L 0 0 1).1,(ends L 0 0 1).2,(ends L 1 1 0).1,(ends L 1 1 0).2];group
theorem gauss (j:ℕ) (L:Lens):wave j L∈SpinChart.fixed:=by
  intro g;apply Lp.ext
  have e:=Lp.coeFn_compMeasurePreserving (wave j L) (gauge_law g)
  have t:=(gauge_law g).quasiMeasurePreserving.ae_eq_comp (representative j L)
  filter_upwards [e,t,representative j L] with x he ht hv
  change gaugeOp g (wave j L) x=wave j L (graph.gauge g x) at he
  change wave j L (graph.gauge g x)=Spin.character j (raw L (graph.gauge g x)) at ht
  change wave j L x=Spin.character j (raw L x) at hv
  rw [he,ht,hv,gauge_raw,Spin.character_conjugate]
def ket (m:ℕ) (L:Lens):SpinChart.fixed:=⟨wave (m+1) L,gauss _ _⟩
theorem transported (F:G) (L:Lens) (j:ℕ):Symmetry.U F (wave j L)=wave j (push F L):=by
  apply test.injective
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (groupWave j)))=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ (groupWave j))
  simp only [←Lp.compMeasurePreserving_comp_apply];apply same;funext w
  change raw L (Symmetry.pull F (observe w))=raw (push F L) (observe w)
  rw [Symmetry.lift,raw_observe,raw_observe];simp only [read,mark_push,Symmetry.frame,Function.comp_apply]
where
  same {f k:Fresh.Bank→SU2} (a:MeasurePreserving f Fresh.P H) (b:MeasurePreserving k Fresh.P H) (v:Lp ℂ 2 H) (e:f=k):
      Lp.compMeasurePreserving _ a v=Lp.compMeasurePreserving _ b v:=by subst k;rfl
theorem physical_action (F:G) (m:ℕ) (L:Lens):Symmetry.fixedUnitary F (ket m L)=ket m (push F L):=Subtype.ext (transported ..)
def two {α:Type*} (a b:α) (h:a≠b):Fin 2 ↪ α:=⟨![a,b],by intro i j e;fin_cases i <;> fin_cases j <;> simp_all⟩
def chordTrack (c:AnalyticCurve):Track:=straight (aSite c 0) (aSite c 1)
def arcTrack (c:AnalyticCurve):Track:=.X (XGraph.ofCurve c)
theorem not_chord (c:AnalyticCurve):arcTrack c≠chordTrack c:=by
  intro e;have n:¬linear (arcTrack c):=c.nonlinear;exact n (e ▸ is_linear ..)
theorem sites_differ (c:AnalyticCurve):aSite c 0≠aSite c 1:=fun e=>zero_ne_one (congrFun e 0 : (0:ℝ)=1)
def chordLens (c:AnalyticCurve):Lens where
  c:=two _ _ (not_chord c)
  v:=two _ _ (sites_differ c)
  onc i j:=by
    have h:=Atlas.marks (aSite c 0) (aSite c 1)
    fin_cases i <;> fin_cases j
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨_,h.1⟩
    · exact ⟨_,h.2⟩
#print axioms physical_action
#print axioms chordLens
end LQG.Kinematics.Graph.Curved.Atlas.Digon


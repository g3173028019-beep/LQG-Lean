import LQG.Kinematics.PinnedGaussCharts
import LQG.Kinematics.FlagSpinCoordinates
/-! Finite chart labels, pushed to global magnetic functions. The
comparison uses another isometry, not an identification of a bare
frame with the holonomy of an open edge. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.Pin
open PL MeasureTheory Spin
open scoped InnerProductSpace
attribute [local instance] Classical.decEq
set_option backward.isDefEq.respectTransparency false
def inc:Flag↪Inc:=⟨fun i=>(i.1,i.2.val),fun i j e=>Prod.ext (congrArg (fun x:Inc=>x.1) e) (Subtype.ext (congrArg (fun x:Inc=>x.2) e))⟩
def raw (w:Fresh.Bank):Seed:=w ∘ inc
theorem raw_law:MeasurePreserving raw Fresh.P NZLaw:=Cubic.reindex inc
def compare:Hilbert→ₗᵢ[ℂ]FlagPW.BankH:=(Lp.compMeasurePreservingₗᵢ ℂ _ raw_law).comp view
def address (J:Finset Flag):J↪Inc:=(⟨Subtype.val,Subtype.val_injective⟩:J↪Flag).trans inc
variable {E:Type*} [Fintype E]
def read (e:E↪Inc):Space E→ₗᵢ[ℂ]FlagPW.BankH:=Lp.compMeasurePreservingₗᵢ ℂ _ (Interval.distinct_frames e)
def tag (e:E↪Inc) (s:E→Label):FlagPW.Mode:=Finsupp.embDomain e (Finsupp.equivFunOnFinite.symm s)
theorem tag_at (e:E↪Inc) (s:E→Label) (i:E):tag e s (e i)=s i:=by rw [tag,Finsupp.embDomain_apply_self];rfl
theorem tag_missing (e:E↪Inc) (s:E→Label) {j:Inc} (h:j∉Set.range e):tag e s j=0:=Finsupp.embDomain_of_notMem_range _ _ _ h
theorem tag_value (e:E↪Inc) (s:E→Label) (w:Fresh.Bank):FlagPW.value (tag e s) w=PW.scale E s*(∏i,coefficient (s i) (w (e i))):=by
  let m:=tag e s;let H:=Finset.univ.map e
  have h:m.support⊆H:=by rw [show m.support=(Finsupp.equivFunOnFinite.symm s).support.map e from Finsupp.support_embDomain _ _];exact Finset.map_subset_map.mpr (Finset.subset_univ _)
  have n:(∏i∈m.support,((m i).twiceJ+1:ℝ))=∏i∈H,((m i).twiceJ+1:ℝ):=by
    apply Finset.prod_subset h;intro i _ ne;rw [Finsupp.notMem_support_iff.mp ne];change (0:ℝ)+1=1;norm_num
  have v:(∏i∈m.support,coefficient (m i) (w i))=∏i∈H,coefficient (m i) (w i):=by
    apply Finset.prod_subset h;intro i _ ne;rw [Finsupp.notMem_support_iff.mp ne];exact Surface.scalar_spin_zero _ rfl _
  change (Real.sqrt (∏i∈m.support,((m i).twiceJ+1:ℝ)):ℂ)*(∏i∈m.support,coefficient (m i) (w i))=_
  rw [n,v];simp only [H,m,Finset.prod_map,tag_at];rfl
theorem raw_state (e:E↪Inc) (s:E→Label):read e (PW.state E s)=FlagPW.basis (tag e s):=by
  let d:=Interval.distinct_frames e;let c:=PW.scale E s;let f:=embed (PW.graphCoefficient E s)
  apply Lp.ext
  have a:=Lp.coeFn_compMeasurePreserving (c • f) d
  have b:=d.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul c f)
  have k:=d.quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) (graphHaar E) (PW.graphCoefficient E s))
  filter_upwards [a,b,k,FlagPW.rep (tag e s)] with w ha hb hk hv
  change read e (c • f) w=(c • f) (w ∘ e) at ha
  change (c • f) (w ∘ e)=c • f (w ∘ e) at hb
  change f (w ∘ e)=∏i,coefficient (s i) (w (e i)) at hk
  change read e (c • f) w=FlagPW.basis (tag e s) w
  rw [ha,hb,hk,hv,tag_value];rfl
theorem compare_local (J:Finset Flag) (v:Space J):compare (cylinder J v)=read (address J) v:=by
  apply Lp.ext
  let l:=finite_law J;let h:=raw_law;let q:=conn_law
  let d:=Interval.distinct_frames (address J)
  have a:=Lp.coeFn_compMeasurePreserving (view (cylinder J v)) h
  have b:=h.quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving (cylinder J v) q)
  have c:=(q.comp h).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_compMeasurePreserving v l)
  filter_upwards [a,b,c,Lp.coeFn_compMeasurePreserving v d] with w ha hb hc hd
  refine ha.trans (hb.trans (hc.trans (Eq.trans ?_ hd.symm)))
  apply congrArg v;funext i;exact congrFun (retrieve (raw w)) i.val
theorem coordinate (J:Finset Flag) (s:J→Label):compare (cylinder J (PW.state J s))=FlagPW.basis (tag (address J) s):=by rw [compare_local,raw_state]
#print axioms tag_value
#print axioms coordinate
end LQG.Kinematics.Graph.Curved.Atlas.Pin


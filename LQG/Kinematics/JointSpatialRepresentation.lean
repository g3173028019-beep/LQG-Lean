import LQG.Kinematics.AnchoredGermEmbedding
/-! Canonical full AL and true Gauss unitary for the single ambient
spatial group, agreeing with both independently constructed actions.
The measure-preserving map is specified on physical edge observables. -/
noncomputable section
namespace LQG.Kinematics.Graph.Curved.Atlas.GermDiff
open PL Set Filter MeasureTheory
set_option backward.isDefEq.respectTransparency false
def T (F:spatial):Pin.Seed→Pin.Seed:=act (canonical F).val
theorem seedLaw (F:spatial):MeasurePreserving (T F) Pin.NZLaw Pin.NZLaw:=(canonical F).property.1.law
theorem T_one (z:Pin.Seed):T 1 z=z:=by
  have e:canonical 1=1:=faithful (by rw [canonical_projects,map_one];rfl)
  rw [T,e];rfl
theorem T_mul (F K:spatial) (z:Pin.Seed):T K (T F z)=T (F*K) z:=by simp only [T,canonical_mul];rfl
def pull (F:spatial) (a:Edge→SU2):Edge→SU2:=Pin.conn (T F (Pin.record a))
theorem law (F:spatial):MeasurePreserving (pull F) Curved.law Curved.law:=Pin.conn_law.comp ((seedLaw F).comp Pin.record_law)
theorem pull_conn (F:spatial) (z:Pin.Seed):pull F (Pin.conn z)=Pin.conn (T F z):=by rw [pull,Pin.retrieve]
theorem spatial_gauge (F:spatial) (g:Point→SU2) (z:Pin.Seed):
    T F (ArcDiff.localGauge g z)=ArcDiff.localGauge (g ∘ F.val) (T F z):=by
  have e: (canonical F).val.1=F.val:=canonical_projects _
  exact ((canonical F).property.1.gauge g z).trans (congrArg (fun v:Point≃ₜPoint=>ArcDiff.localGauge (g ∘ v) (T F z)) e)
theorem covariance (F:spatial) (g:Point→SU2) (a:Edge→SU2):pull F (graph.gauge g a)=graph.gauge (g ∘ F.val) (pull F a):=by
  unfold pull;rw [ArcDiff.gauge_record,spatial_gauge,ArcDiff.gauge_conn]
def U (F:spatial):Hilbert→ₗᵢ[ℂ]Hilbert:=Lp.compMeasurePreservingₗᵢ ℂ _ (law F)
def onPins (F:spatial):Pin.Wave→ₗᵢ[ℂ]Pin.Wave:=Lp.compMeasurePreservingₗᵢ ℂ _ (seedLaw F)
theorem natural (F:spatial) (u:Hilbert):Pin.view (U F u)=onPins F (Pin.view u):=by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ _)=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ _)
  simp only [←Lp.compMeasurePreserving_comp_apply];apply ArcDiff.eq_pull;exact funext (pull_conn F)
theorem U_mul (F K:spatial) (u:Hilbert):U F (U K u)=U (F*K) u:=by
  apply Pin.view.injective;rw [natural,natural,natural]
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ _)=Lp.compMeasurePreserving _ _ _
  rw [←Lp.compMeasurePreserving_comp_apply];apply ArcDiff.eq_pull;exact funext (T_mul F K)
theorem U_one (v:Hilbert):U 1 v=v:=by
  apply Pin.view.injective;rw [natural];apply Lp.ext
  filter_upwards [Lp.coeFn_compMeasurePreserving (Pin.view v) (seedLaw 1)] with z h
  exact h.trans (congrArg (Pin.view v) (T_one z))
def unit (F:spatial):Hilbert≃ₗᵢ[ℂ]Hilbert:=LinearIsometryEquiv.ofSurjective (U F)
  (fun u=>⟨U F⁻¹ u,by rw [U_mul,mul_inv_cancel,U_one]⟩)
theorem gauge_natural (F:spatial) (g:Point→SU2) (v:Hilbert):gaugeOp g (U F v)=U F (gaugeOp (g ∘ F.val) v):=by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ _)=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ _)
  simp only [←Lp.compMeasurePreserving_comp_apply];apply ArcDiff.eq_pull;exact funext (covariance F g)
def gaussOp (F:spatial):SpinChart.fixed→ₗᵢ[ℂ]SpinChart.fixed where
  toFun v:=⟨U F v.val,fun g=>by rw [gauge_natural,v.property]⟩
  map_add' u v:=Subtype.ext (map_add (U F) u.val v.val)
  map_smul' z v:=Subtype.ext (map_smul (U F) z v.val)
  norm_map' v:=(U F).norm_map v.val
def gauss (F:spatial):SpinChart.fixed≃ₗᵢ[ℂ]SpinChart.fixed:=LinearIsometryEquiv.ofSurjective (gaussOp F)
  (fun v=>⟨gaussOp F⁻¹ v,Subtype.ext (by change U F (U F⁻¹ v.val)=v.val;rw [U_mul,mul_inv_cancel,U_one])⟩)
theorem arc_agrees (F:ArcDiff.G) (u:Hilbert):U ⟨F.val,arc_in F⟩ u=ArcDiff.U F u:=by
  let p:Lifts:=⟨arcPair F,arc_good F,arc_good F⁻¹⟩
  have eq:canonical ⟨F.val,arc_in F⟩=p:=faithful (canonical_projects _)
  apply Pin.view.injective;rw [natural,ArcDiff.natural];apply ArcDiff.eq_pull
  change act (canonical _).val=ArcDiff.reindex F;rw [eq];rfl
theorem whole_agrees (F:Symmetry.G) (a:ContDiff ℝ 1 F.val) (b:ContDiff ℝ 1 F.val.symm) (u:Hilbert):
    U ⟨F.val,whole_in F a b⟩ u=Symmetry.U F u:=by
  let p:Lifts:=⟨wholePair F,whole_good F a,whole_good F⁻¹ b⟩
  have eq:canonical ⟨F.val,whole_in F a b⟩=p:=faithful (canonical_projects _)
  apply Pin.view.injective;rw [natural]
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)=Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ u)
  simp only [←Lp.compMeasurePreserving_comp_apply];apply ArcDiff.eq_pull;funext z
  change Pin.conn (act (canonical _).val z)=Symmetry.pull F (Pin.conn z);rw [eq];exact whole_conn F z
#print axioms U_mul
#print axioms gauss
#print axioms whole_agrees
#print axioms arc_agrees
end LQG.Kinematics.Graph.Curved.Atlas.GermDiff

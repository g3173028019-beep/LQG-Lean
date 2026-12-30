import LQG.Kinematics.IntrinsicCompetingMeasureGrid
import LQG.Kinematics.IntrinsicGraphPrivateFlux
import LQG.Kinematics.NonabelianPrivateHaarMoment
/-! Haar spin moments of a competing probability vanish on every
nontrivial finite-mesh edge from path composition and invariance under
ordinary compactly supported smooth surface fluxes alone. The competitor
may be singular and no prior cylindrical Haar marginal is assumed. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Candidate
open PL Set MeasureTheory Spin Spin.PW PrivateCut
open Surface (SmoothSmear expectation expect_eq)
set_option backward.isDefEq.respectTransparency false
def SmoothInvariant (ν:Measure Connection):Prop:=∀c x (k:SmoothSmear),MeasurePreserving (Slices.pulse (slice c x) k.field) ν ν
theorem true_smooth:SmoothInvariant law:=fun c x k=>Slices.invariant .. 
theorem compare_on_frames (ν:Measure Connection) [IsProbabilityMeasure ν] (coh:ComposeLaw ν)
    {f g:Connection→ℂ} (mf:Measurable f) (mg:Measurable g) (eq:∀w,f (observe w)=g (observe w)):
    ∫a,f a ∂ν=∫a,g a ∂ν:=by
  have eqI (v:Connection→ℂ) (mv:Measurable v):(∫A,v A ∂ν)=∫w,v (observe w) ∂ν.map pin:=by
    conv_lhs=>rw [←represented ν coh]
    exact integral_map observe_meas.aemeasurable mv.aestronglyMeasurable
  rw [eqI _ mf,eqI _ mg];exact integral_congr_ae (Filter.Eventually.of_forall eq)
def split {I:Type*} (M:Mesh I) (j:M.Edges) (t:ℝ) (A:Connection):Moment.Raw M.Edges:=(M.read A,A (leftPart M j t),A (rightPart M j t))
theorem split_meas {I:Type*} (M:Mesh I) (j:M.Edges) (t:ℝ):Measurable (split M j t):=
  M.law_on_cells.measurable.prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
theorem nontrivial_zero (ν:Measure Connection) [IsProbabilityMeasure ν] (coh:ComposeLaw ν) (inv:SmoothInvariant ν)
    {I:Type*} [Fintype I] (M:Mesh I) (s:M.Edges→Label) (j:M.Edges) (nontrivial:(s j).twiceJ≠0):
    ∫A,(graphCoefficient _ s) (M.read A) ∂ν=0:=by
  classical
  obtain ⟨t,inside,_,away⟩:=physical_cell_site M j
  let c:=M.lines j.1;let p:=(chart c).path t;let S:=slice c t
  let μ:=ν.map (split M j t)
  letI:IsProbabilityMeasure μ:=(Measure.isProbabilityMeasure_map_iff (split_meas M j t).aemeasurable).mpr inferInstance
  let f:=graphCoefficient _ s
  apply Moment.annihilate μ j s nontrivial;intro g
  obtain ⟨sm,eq⟩:=graph_smooth M S p g
  let ap:=Slices.pulse S sm.field
  have mp:MeasurePreserving ap ν ν:=inv c t sm
  have meas:Measurable (fun A:Connection=>f (M.read A)):=f.continuous.measurable.comp M.law_on_cells.measurable
  have keep:=integral_map mp.measurable.aemeasurable (meas.aestronglyMeasurable (μ:=ν.map ap))
  rw [mp.map_eq] at keep
  rw [expect_eq,show μ=ν.map (split M j t) from rfl,integral_map (split_meas M j t).aemeasurable (Moment.probe j f g).continuous.aestronglyMeasurable]
  apply Eq.trans _ keep.symm
  apply compare_on_frames ν coh ((Moment.probe j f g).continuous.measurable.comp (split_meas M j t)) (meas.comp mp.measurable)
  intro w
  change f (Moment.update j (g,split M j t (observe w)))=f (M.read (Slices.pulse S sm.field (observe w)))
  rw [eq,one_edge M j inside away g w];rfl
#print axioms nontrivial_zero
end LQG.Kinematics.Graph.AnalyticLines.Candidate

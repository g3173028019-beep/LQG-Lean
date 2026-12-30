import LQG.Kinematics.IntrinsicFluxInvariantMoments
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
/-! The intrinsic AL measure is uniquely selected among all (including
singular) candidate path-law probabilities by invariance under compactly
supported smooth SU(2) flux smearings. We need only the separating
clock-level surfaces; no Haar, density, or spatial diffeomorphism
invariance assumption about the competitor is used. -/
noncomputable section
namespace LQG.Kinematics.Graph.AnalyticLines.Candidate
open PL Set MeasureTheory MeasureTheory.Measure Spin Spin.PW
open Surface (expectation expect_eq scalar_spin_zero)
set_option backward.isDefEq.respectTransparency false
theorem same_moment (ν:Measure Connection) [IsProbabilityMeasure ν] (h:ComposeLaw ν) (i:SmoothInvariant ν)
    {I:Type*} [Fintype I] (M:Mesh I) (s:M.Edges→Label):
    ∫A,graphCoefficient _ s (M.read A) ∂ν=∫A,graphCoefficient _ s (M.read A) ∂law:=by
  classical
  by_cases z:∀e,(s e).twiceJ=0
  · have one (v:M.Edges→SU2):graphCoefficient _ s v=1:=by
      change (∏e,coefficient (s e) (v e))=1;simp [scalar_spin_zero _ (z _)]
    simp [one]
  · push Not at z;obtain ⟨j,ne⟩:=z
    rw [nontrivial_zero ν h i M s j ne,nontrivial_zero law true_composition true_smooth M s j ne]
theorem mesh_haar (ν:Measure Connection) [IsProbabilityMeasure ν] (h:ComposeLaw ν) (i:SmoothInvariant ν)
    {I:Type*} [Fintype I] (M:Mesh I):MeasurePreserving M.read ν (Infinite.edgeLaw M.Edges):=by
  classical
  let μ:=ν.map M.read;let η:=law.map M.read
  have m:=M.law_on_cells.measurable
  letI:IsProbabilityMeasure μ:=(isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance
  letI:IsProbabilityMeasure η:=(isProbabilityMeasure_map_iff m.aemeasurable).mpr inferInstance
  let D:=expectation μ-expectation η
  have cover:graphSpan M.Edges≤D.ker:=by
    apply Submodule.span_le.mpr;rintro _ ⟨s,rfl⟩
    change expectation μ _-expectation η _=0
    rw [expect_eq,expect_eq];apply sub_eq_zero.mpr
    change (∫x,graphCoefficient _ s x ∂ν.map M.read)=∫x,graphCoefficient _ s x ∂law.map M.read
    rw [integral_map m.aemeasurable (graphCoefficient _ s).continuous.aestronglyMeasurable,
        integral_map m.aemeasurable (graphCoefficient _ s).continuous.aestronglyMeasurable]
    exact same_moment ν h i M s
  have all(f:C(M.Edges→SU2,ℂ)):expectation μ f=expectation η f:=
    sub_eq_zero.mp (closure_minimal cover D.isClosed_ker (graph_uniform_total _ f))
  refine ⟨m,Eq.trans (b:=η) ?_ M.law_on_cells.map_eq⟩;change μ=η
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure;intro f
  let g:C(M.Edges→SU2,ℂ):=⟨fun x=>(f x:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have eql:=all g;rw [expect_eq,expect_eq] at eql
  change (∫x,(f x:ℂ) ∂μ)=∫x,(f x:ℂ) ∂η at eql
  rw [integral_complex_ofReal,integral_complex_ofReal] at eql;exact_mod_cast eql
theorem unique (ν:Measure Connection) [IsProbabilityMeasure ν] (h:ComposeLaw ν):SmoothInvariant ν↔ν=law:=by
  constructor
  · intro i;exact cell_ext ν h (fun B=>mesh_haar ν h i (grid B))
  · rintro rfl;exact true_smooth
#print axioms mesh_haar
#print axioms unique
end LQG.Kinematics.Graph.AnalyticLines.Candidate
